#include "threads/thread.h"
#include <debug.h>
#include <stddef.h>
#include <random.h>
#include <stdio.h>
#include <string.h>
#include "threads/flags.h"
#include "threads/interrupt.h"
#include "threads/intr-stubs.h"
#include "threads/palloc.h"
#include "threads/switch.h"
#include "threads/synch.h"
#include "threads/vaddr.h"
#ifdef USERPROG
#include "userprog/process.h"
#endif

#define THREAD_MAGIC 0xcd6abf4b


#define MLQ_LEVELS 3
#define MLQ_Q0 0
#define MLQ_Q1 1
#define MLQ_Q2 2
static const int mlq_quanta[MLQ_LEVELS] = {2, 4, 8}; // Q0=2, Q1=4, Q2=8 

static struct list mlq_ready[MLQ_LEVELS]; //각 레벨 READY 큐(FIFO) 
static int mlq_highest_nonempty;          // 비어있지 않은 가장 높은 레벨(Q0..Q2) 

// Q0..Q2 중 가장 높은(숫자 작은) 레벨을 찾아 저장 
static inline void
mlq_recompute_highest (void) {
  for (int i = MLQ_Q0; i <= MLQ_Q2; ++i) {
    if (!list_empty (&mlq_ready[i])) { mlq_highest_nonempty = i; return; }
  }
  mlq_highest_nonempty = MLQ_Q2; // 전부 비었으면 의미상 최하로 둠 
}

// 레벨표시용 priority 매핑: Q0=63, Q1=47, Q2=31 
static inline void
mlq_update_priority (struct thread *t) {
  static const int map[MLQ_LEVELS] = {63, 47, 31};
  t->priority = map[t->mlq_level];
}

// (비-mlfqs) 우선순위별 Ready 큐 (FIFO) 
struct list ready_queues[PRI_MAX + 1];
int highest_ready_pri;


static struct list all_list;
static struct list sleep_list;
static int64_t next_tick_to_wakeup = INT64_MAX;


static struct thread *idle_thread;
static struct thread *initial_thread;


static struct lock tid_lock;


struct kernel_thread_frame {
  void *eip;
  thread_func *function;
  void *aux;
};

/* 통계 */
static long long idle_ticks;
static long long kernel_ticks;
static long long user_ticks;

/* Scheduling */
#define TIME_SLICE 4
static unsigned thread_ticks;

bool thread_mlfqs;

/* 내부 선언 */
static void kernel_thread (thread_func *, void *aux);
static void idle (void *aux UNUSED);
static struct thread *running_thread (void);
static struct thread *next_thread_to_run (void);
static void init_thread (struct thread *, const char *name, int priority);
static bool is_thread (struct thread *) UNUSED;
static void *alloc_frame (struct thread *, size_t size);
static void schedule (void);
void thread_schedule_tail (struct thread *prev);
static tid_t allocate_tid (void);


static void
update_next_tick_to_wakeup (int64_t tick) {
  next_tick_to_wakeup =
      (next_tick_to_wakeup > tick) ? tick : next_tick_to_wakeup;
}

int64_t
get_next_tick_to_wakeup (void) {
  return next_tick_to_wakeup;
}


void
thread_foreach (thread_action_func *func, void *aux) {
  struct list_elem *e;
  ASSERT (intr_get_level () == INTR_OFF);
  for (e = list_begin (&all_list); e != list_end (&all_list);
       e = list_next (e)) {
    struct thread *t = list_entry (e, struct thread, allelem);
    func (t, aux);
  }
}

void
thread_init (void) {
  ASSERT (intr_get_level () == INTR_OFF);

  lock_init (&tid_lock);

  for (int i = PRI_MIN; i <= PRI_MAX; i++)
    list_init (&ready_queues[i]);
  highest_ready_pri = PRI_MIN;

  /* MLQ(-mlfqs 전용) 초기화 */
  for (int l = 0; l < MLQ_LEVELS; ++l) list_init (&mlq_ready[l]);
  mlq_highest_nonempty = MLQ_Q2;

  list_init (&all_list);
  list_init (&sleep_list);

  initial_thread = running_thread ();
  init_thread (initial_thread, "main", PRI_DEFAULT);
  initial_thread->status = THREAD_RUNNING;
  initial_thread->tid = allocate_tid ();
}

void
thread_start (void) {
  struct semaphore idle_started;
  sema_init (&idle_started, 0);
  thread_create ("idle", PRI_MIN, idle, &idle_started);

  intr_enable ();
  sema_down (&idle_started);
}

/* -------------------- Tick Handler -------------------- */
void
thread_tick (void) {
  struct thread *t = thread_current ();

  /* 통계 */
  if (t == idle_thread)
    idle_ticks++;
#ifdef USERPROG
  else if (t->pagedir != NULL)
    user_ticks++;
#endif
  else
    kernel_ticks++;

  if (thread_mlfqs) {
    // Simplified MLFQ 규칙
    enum intr_level old_lv = intr_disable ();

    //  READY 큐의 스레드들 age++ 승급(20 도달 시 한 단계 상승, age=0)
    for (int l = MLQ_Q0; l <= MLQ_Q2; ++l) {
      struct list_elem *e = list_begin (&mlq_ready[l]);
      while (e != list_end (&mlq_ready[l])) {
        struct thread *th = list_entry (e, struct thread, elem);
        e = list_next (e);                
        th->mlq_age++;
        if (th->mlq_age >= 20 && th->mlq_level > MLQ_Q0) {
          list_remove (&th->elem);
          th->mlq_level -= 1;          
          th->mlq_age = 0;
          mlq_update_priority (th);
          list_push_back (&mlq_ready[th->mlq_level], &th->elem);
        }
      }
    }
    mlq_recompute_highest ();

    //  러닝 스레드 타임슬라이스 감소, 소진 시 강등(슬라이스 리셋)
    if (t != idle_thread) {
      t->mlq_time_left--;
      if (t->mlq_time_left <= 0) {
        if (t->mlq_level < MLQ_Q2) t->mlq_level += 1;   //강등
        t->mlq_time_left = mlq_quanta[t->mlq_level];
        mlq_update_priority (t);
        intr_set_level (old_lv);
        intr_yield_on_return ();         /* 강등 즉시 선점 */
        return;
      }
    }

    // 상위 큐가 비어있지 않으면 하위 큐 실행 금지(즉시 선점) */
    if (t == idle_thread || t->mlq_level > mlq_highest_nonempty) {
      intr_set_level (old_lv);
      intr_yield_on_return ();
      return;
    }

    intr_set_level (old_lv);             /* MLQ 블록 정상 종료 */

  } else {

    // 비-MLFQS (RR)
    static int aging_counter = 0;
    if (++aging_counter >= 4) {         
      aging_counter = 0;

      enum intr_level old = intr_disable ();
      for (int p = PRI_MIN; p <= PRI_MAX; ++p) {
        struct list_elem *e = list_begin (&ready_queues[p]);
        while (e != list_end (&ready_queues[p])) {
          struct thread *th = list_entry (e, struct thread, elem);
          e = list_next (e);
          if (th->priority < PRI_MAX) {
            list_remove (&th->elem);
            th->priority++;
            list_push_back (&ready_queues[th->priority], &th->elem);
            if (th->priority > highest_ready_pri)
              highest_ready_pri = th->priority;
          }
        }
      }
      /* 에이징으로 더 높은 우선순위가 생겼다면 즉시 선점 */
      bool preempt = (highest_ready_pri > thread_current ()->priority);
      intr_set_level (old);
      if (preempt) intr_yield_on_return ();
    }

    if (++thread_ticks >= TIME_SLICE)
      intr_yield_on_return ();
  }
}


void
thread_print_stats (void) {
  printf ("Thread: %lld idle ticks, %lld kernel ticks, %lld user ticks\n",
          idle_ticks, kernel_ticks, user_ticks);
}


tid_t
thread_create (const char *name, int priority,
               thread_func *function, void *aux) {
  struct thread *t;
  struct kernel_thread_frame *kf;
  struct switch_entry_frame *ef;
  struct switch_threads_frame *sf;
  tid_t tid;
  enum intr_level old_level;

  ASSERT (function != NULL);

  t = palloc_get_page (PAL_ZERO);
  if (t == NULL)
    return TID_ERROR;

  init_thread (t, name, priority);
  tid = t->tid = allocate_tid ();

  old_level = intr_disable ();   

  kf = alloc_frame (t, sizeof *kf);
  kf->eip = NULL;
  kf->function = function;
  kf->aux = aux;

  ef = alloc_frame (t, sizeof *ef);
  ef->eip = (void (*) (void)) kernel_thread;

  sf = alloc_frame (t, sizeof *sf);
  sf->eip = switch_entry;
  sf->ebp = 0;


  thread_unblock (t);


  intr_set_level (old_level);

  // 선점 판단
  if (!thread_mlfqs) {
    if (t->priority > thread_current ()->priority)
      thread_yield ();
  } else {
    // MLQ: Q1/Q2 실행 중 Q0가 들어오면 즉시 선점
    struct thread *cur = thread_current ();
    if (cur != idle_thread && cur->mlq_level > t->mlq_level)
      thread_yield ();
  }

  return tid;
}


void
thread_block (void) {
  ASSERT (!intr_context ());
  ASSERT (intr_get_level () == INTR_OFF);

  thread_current ()->status = THREAD_BLOCKED;
  schedule ();
}

void
thread_unblock (struct thread *t) {
  enum intr_level old_level;
  ASSERT (is_thread (t));

  old_level = intr_disable ();
  ASSERT (t->status == THREAD_BLOCKED);

  if (thread_mlfqs) {
    list_push_back (&mlq_ready[t->mlq_level], &t->elem);
    mlq_recompute_highest ();
  } else {
    list_push_back (&ready_queues[t->priority], &t->elem);
    if (t->priority > highest_ready_pri)
      highest_ready_pri = t->priority;
  }

  t->status = THREAD_READY;

  intr_set_level (old_level);
}


void
thread_sleep (int64_t tick) {
  struct thread *cur;
  enum intr_level old_level;

  old_level = intr_disable ();
  cur = thread_current ();
  ASSERT (cur != idle_thread);

  update_next_tick_to_wakeup (cur->wakeup_tick = tick);
  list_push_back (&sleep_list, &cur->elem);

  thread_block ();
  intr_set_level (old_level);
}

void
thread_wakeup (int64_t current_tick) {
  struct list_elem *e;
  next_tick_to_wakeup = INT64_MAX;

  e = list_begin (&sleep_list);
  while (e != list_end (&sleep_list)) {
    struct thread *t = list_entry (e, struct thread, elem);
    if (current_tick >= t->wakeup_tick) {
      e = list_remove (&t->elem);
      thread_unblock (t);
    } else {
      e = list_next (e);
      update_next_tick_to_wakeup (t->wakeup_tick);
    }
  }
}


const char *
thread_name (void) {
  return thread_current ()->name;
}

struct thread *
thread_current (void) {
  struct thread *t = running_thread ();
  ASSERT (is_thread (t));
  ASSERT (t->status == THREAD_RUNNING);
  return t;
}

tid_t
thread_tid (void) {
  return thread_current ()->tid;
}

void
thread_exit (void) {
  ASSERT (!intr_context ());

#ifdef USERPROG
  process_exit ();
#endif

  intr_disable ();
  list_remove (&thread_current ()->allelem);
  thread_current ()->status = THREAD_DYING;
  schedule ();
  NOT_REACHED ();
}

void
thread_yield (void) {
  struct thread *cur = thread_current ();
  enum intr_level old_level;

  ASSERT (!intr_context ());

  old_level = intr_disable ();
  if (cur != idle_thread) {
    if (thread_mlfqs) {
      list_push_back (&mlq_ready[cur->mlq_level], &cur->elem);
      mlq_recompute_highest ();
    } else {
      list_push_back (&ready_queues[cur->priority], &cur->elem);
      if (cur->priority > highest_ready_pri)
        highest_ready_pri = cur->priority;
    }
  }
  cur->status = THREAD_READY;
  schedule ();
  intr_set_level (old_level);
}

void
thread_set_priority (int new_priority) {
  if (thread_mlfqs) return; /* MLQ 모드에서는 무시 */

  enum intr_level old = intr_disable ();
  struct thread *cur = thread_current ();
  int oldp = cur->priority;

  cur->priority = new_priority;

 
  bool need_yield = (new_priority < oldp) && (highest_ready_pri > new_priority);

  intr_set_level (old);

  if (need_yield) {
    if (intr_context ())
      intr_yield_on_return ();
    else
      thread_yield ();
  }
}

int
thread_get_priority (void) {
  return thread_current ()->priority;
}


void thread_set_nice (int nice UNUSED) {}
int thread_get_nice (void) { return 0; }
int thread_get_load_avg (void) { return 0; }
int thread_get_recent_cpu (void) { return 0; }

static void
idle (void *idle_started_ UNUSED) {
  struct semaphore *idle_started = idle_started_;
  idle_thread = thread_current ();
  sema_up (idle_started);

  for (;;) {
    intr_disable ();
    thread_block ();
    asm volatile ("sti; hlt" : : : "memory");
  }
}


static void
kernel_thread (thread_func *function, void *aux) {
  ASSERT (function != NULL);
  intr_enable ();
  function (aux);
  thread_exit ();
}

struct thread *
running_thread (void) {
  uint32_t *esp;
  asm ("mov %%esp, %0" : "=g"(esp));
  return pg_round_down (esp);
}

static bool
is_thread (struct thread *t) {
  return t != NULL && t->magic == THREAD_MAGIC;
}

static void
init_thread (struct thread *t, const char *name, int priority) {
  ASSERT (t != NULL);
  ASSERT (PRI_MIN <= priority && priority <= PRI_MAX);
  ASSERT (name != NULL);

  memset (t, 0, sizeof *t);
  t->status = THREAD_BLOCKED;
  strlcpy (t->name, name, sizeof t->name);
  t->stack = (uint8_t *) t + PGSIZE;

  
  t->priority = priority;


  t->mlq_level = MLQ_Q0;
  t->mlq_age = 0;
  t->mlq_time_left = mlq_quanta[t->mlq_level];
  if (thread_mlfqs) mlq_update_priority (t);

  t->magic = THREAD_MAGIC;
  list_push_back (&all_list, &t->allelem);
}

static void *
alloc_frame (struct thread *t, size_t size) {
  ASSERT (is_thread (t));
  ASSERT (size % sizeof (uint32_t) == 0);
  t->stack -= size;
  return t->stack;
}

static struct thread *
next_thread_to_run (void) {
  if (thread_mlfqs) {
    for (int l = MLQ_Q0; l <= MLQ_Q2; ++l) {
      if (!list_empty (&mlq_ready[l])) {
        struct list_elem *e = list_pop_front (&mlq_ready[l]);
        mlq_recompute_highest ();
        return list_entry (e, struct thread, elem);
      }
    }
    return idle_thread;
  }

  for (int p = highest_ready_pri; p >= PRI_MIN; p--) {
    if (!list_empty (&ready_queues[p])) {
      struct list_elem *e = list_pop_front (&ready_queues[p]);
      if (list_empty (&ready_queues[p])) {
        int new_high = p - 1;
        while (new_high >= PRI_MIN && list_empty (&ready_queues[new_high]))
          new_high--;
        highest_ready_pri = (new_high < PRI_MIN) ? PRI_MIN : new_high;
      }
      return list_entry (e, struct thread, elem);
    }
  }
  return idle_thread;
}


void
thread_schedule_tail (struct thread *prev) {
  struct thread *cur = running_thread ();
  ASSERT (intr_get_level () == INTR_OFF);
  cur->status = THREAD_RUNNING;

  if (!thread_mlfqs)
    thread_ticks = 0;

#ifdef USERPROG
  process_activate ();
#endif

  if (prev != NULL && prev->status == THREAD_DYING && prev != initial_thread) {
    ASSERT (prev != cur);
    palloc_free_page (prev);
  }
}

static void
schedule (void) {
  struct thread *cur = running_thread ();
  struct thread *next = next_thread_to_run ();
  struct thread *prev = NULL;

  ASSERT (intr_get_level () == INTR_OFF);
  ASSERT (cur->status != THREAD_RUNNING);
  ASSERT (is_thread (next));

  if (cur != next)
    prev = switch_threads (cur, next);
  thread_schedule_tail (prev);
}

static tid_t
allocate_tid (void) {
  static tid_t next_tid = 1;
  tid_t tid;
  lock_acquire (&tid_lock);
  tid = next_tid++;
  lock_release (&tid_lock);
  return tid;
}

uint32_t thread_stack_ofs = offsetof (struct thread, stack);
