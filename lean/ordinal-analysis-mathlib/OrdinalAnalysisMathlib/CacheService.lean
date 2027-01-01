import ArithmeticCoding.RegisterCompiler
import OrdinalAnalysis.Chronological

/-!
# Bounded service of an addressed numerical stream

Search terms · bounded loop | chronological oracle | first failed edge |
reverse stack cache | fresh reply | abort | ground-script compiler §3

An address specifies how far to fill, never the index of a fresh read.
The only stream call in `fill` uses the current counter. A hit pops a
*copy* of the stack. The proof uses the chronological transcript of
`OrdinalAnalysis.Chronological` to identify the resulting query behavior.
The cache below implements a bounded loop with the local stack operations
of the paper. Cost of a numerical encoding of stacks is outside this model.
-/
set_option autoImplicit false
namespace Ground.Cache

abbrev Stream := Nat → Nat
abbrev Test := Nat → Nat → Nat

structure Store where
  next : Nat
  stack : List Nat
  deriving Repr

structure Answer where
  index : Nat
  store : Store
  deriving Repr

/-- A failed comparison exits the *whole* program, carrying the final
consumed prefix for observation. Normal returns keep the evolving store. -/
abbrev M := StateT Store (Except Answer)

def empty : Store := ⟨0, []⟩

/-- One fresh reply, compared to its immediate predecessor if present. -/
def push (p : Test) (s : Store) (y : Nat) : Except Answer Store :=
  let t : Store := ⟨s.next+1, y :: s.stack⟩
  match s.stack with
  | [] => .ok t
  | x :: _ => if p y x = 1 then .ok t else .error ⟨s.next-1, t⟩

/-- On the failure branch the remaining bounded iterations are discarded. -/
def fill (p : Test) (f : Stream) : Nat → Store → Except Answer Store
  | 0, s => .ok s
  | d+1, s =>
    match push p s (f s.next) with
    | .error a => .error a
    | .ok t => fill p f d t

def lookup (s : Store) (j : Nat) : Nat :=
  (s.stack.drop (s.next - (j+1))).headD 0

def read (p : Test) (f : Stream) (j : Nat) : M Nat := fun s =>
  match fill p f (j+1-s.next) s with
  | .error a => .error a
  | .ok t => .ok (lookup t j, t)

/-- The following stream-indexed objects specify cache contents. The
executable operations above have no access to them. -/
def entries (f : Stream) : Nat → List Nat
  | 0 => []
  | i+1 => f i :: entries f i

def stash (f : Stream) (i : Nat) : Store := ⟨i, entries f i⟩

def Clean (p : Test) (f : Stream) (i : Nat) : Prop :=
  ∀ j, j+1 < i → p (f (j+1)) (f j) = 1

def First (p : Test) (f : Stream) (m : Nat) : Prop :=
  (∀ i, i < m → p (f (i+1)) (f i) = 1) ∧ p (f (m+1)) (f m) ≠ 1

theorem entries_length (f : Stream) (i : Nat) : (entries f i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [entries, ih]

theorem lookup_stash (f : Stream) {i j : Nat} (h : j < i) :
    lookup (stash f i) j = f j := by
  unfold lookup stash
  change ((entries f i).drop (i-(j+1))).headD 0 = f j
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : j = i
    · subst j
      rw [Nat.sub_self]
      rfl
    · rw [show i+1-(j+1) = (i-(j+1))+1 by omega, entries]
      exact ih (by omega)

theorem read_hit (p : Test) (f : Stream) {i j : Nat} (h : j < i) :
    (read p f j).run (stash f i) = .ok (f j, stash f i) := by
  simp only [StateT.run, read, show (stash f i).next = i from rfl,
    show j+1-i = 0 by omega, fill, lookup_stash f h]

theorem push_spec {p : Test} {f : Stream} {i : Nat} (h : Clean p f i) :
    (push p (stash f i) (f i) = .ok (stash f (i+1)) ∧ Clean p f (i+1)) ∨
    (∃ m, i = m+1 ∧ push p (stash f i) (f i) = .error ⟨m, stash f (m+2)⟩ ∧
      First p f m) := by
  cases i with
  | zero => exact .inl ⟨rfl, fun j hj => by omega⟩
  | succ m =>
    by_cases pass : p (f (m+1)) (f m) = 1
    · left
      refine ⟨by simp [push, stash, entries, pass], ?_⟩
      intro j hj
      by_cases e : j = m
      · exact e.symm ▸ pass
      · exact h j (by omega)
    · right
      exact ⟨m, rfl, by simp [push, stash, entries, pass],
        fun j hj => h j (by omega), pass⟩

/-- The two possible outcomes after exactly the supplied budget or an
early abort. In the latter case the final draw is within the budget. -/
theorem fill_spec {p : Test} {f : Stream} {i : Nat} (h : Clean p f i) (d : Nat) :
    (fill p f d (stash f i) = .ok (stash f (i+d)) ∧ Clean p f (i+d)) ∨
    (∃ m, i ≤ m+1 ∧ m+2 ≤ i+d ∧
       fill p f d (stash f i) = .error ⟨m, stash f (m+2)⟩ ∧ First p f m) := by
  induction d generalizing i with
  | zero => exact .inl ⟨rfl, h⟩
  | succ d ih =>
    rw [fill, show (stash f i).next = i from rfl]
    rcases push_spec h with ⟨step,h'⟩ | ⟨m,e,step,first⟩
    · rw [step]
      have arith : i+(d+1) = (i+1)+d := by omega
      rw [arith]
      rcases ih h' with done | ⟨m,lower,upper,stop,first⟩
      · exact .inl done
      · exact .inr ⟨m,by omega,upper,stop,first⟩
    · exact .inr ⟨m,by omega,by omega,by rw [step],first⟩

theorem read_spec {p : Test} {f : Stream} {i : Nat} (h : Clean p f i) (j : Nat) :
    ((read p f j).run (stash f i) = .ok (f j, stash f (max i (j+1))) ∧
      Clean p f (max i (j+1))) ∨
    (∃ m, i ≤ m+1 ∧ m+1 ≤ j ∧
      (read p f j).run (stash f i) = .error ⟨m, stash f (m+2)⟩ ∧ First p f m) := by
  have hf := fill_spec h (j+1-i)
  rw [show i+(j+1-i) = max i (j+1) by omega] at hf
  rcases hf with ⟨done,clean⟩ | ⟨m,lower,upper,stop,first⟩
  · left
    refine ⟨?_,clean⟩
    simp only [StateT.run, read, show (stash f i).next = i from rfl, done,
      lookup_stash f (show j < max i (j+1) by omega)]
  · right
    refine ⟨m,lower,by omega,?_,first⟩
    simp only [StateT.run, read, show (stash f i).next = i from rfl, stop]


/-- A cache-respecting computation refines its addressed value at every
clean prefix. Binds retain the same cache. There is no reinitialization
between subprograms or successive iterations. -/
def Sim (p : Test) (f : Stream) {α : Type} (x : M α) (a : α) : Prop :=
  ∀ i, Clean p f i →
    (∃ k, i ≤ k ∧ x.run (stash f i) = .ok (a, stash f k) ∧ Clean p f k) ∨
    (∃ m, i ≤ m+1 ∧ x.run (stash f i) = .error ⟨m, stash f (m+2)⟩ ∧ First p f m)

theorem Sim.pure_ (p : Test) (f : Stream) {α : Type} (a : α) :
    Sim p f (pure a) a := fun i hi => .inl ⟨i, Nat.le_refl i, rfl, hi⟩

theorem bind_ok {α β : Type} {x : M α} {k : α → M β} {a : α} {s t : Store}
    (h : x.run s = .ok (a, t)) : (x >>= k).run s = (k a).run t := by
  change (x.run s >>= fun r => (k r.1).run r.2) = _
  rw [h]
  rfl

theorem bind_exit {α β : Type} {x : M α} {k : α → M β} {a : Answer} {s : Store}
    (h : x.run s = .error a) : (x >>= k).run s = .error a := by
  change (x.run s >>= fun r => (k r.1).run r.2) = _
  rw [h]
  rfl

theorem Sim.bind {p : Test} {f : Stream} {α β : Type} {x : M α} {a : α}
    {k : α → M β} {b : β} (hx : Sim p f x a) (hk : Sim p f (k a) b) :
    Sim p f (x >>= k) b := by
  intro i hi
  rcases hx i hi with ⟨j,le,ok,hj⟩ | ⟨m,le,stop,first⟩
  · rcases hk j hj with ⟨r,le',done,hr⟩ | ⟨m,le',stop,first⟩
    · exact .inl ⟨r,Nat.le_trans le le',(bind_ok ok).trans done,hr⟩
    · exact .inr ⟨m,Nat.le_trans le le',(bind_ok ok).trans stop,first⟩
  · exact .inr ⟨m,le,bind_exit stop,first⟩

theorem read_sim (p : Test) (f : Stream) (j : Nat) : Sim p f (read p f j) (f j) := by
  intro i hi
  rcases read_spec hi j with ⟨done,hk⟩ | ⟨m,le,_,stop,first⟩
  · exact .inl ⟨_,Nat.le_max_left _ _,done,hk⟩
  · exact .inr ⟨m,le,stop,first⟩

theorem run_sim (p : Test) (f : Stream) {n : Nat} (c : Code n) (v : Fin n → Nat) :
    Sim p f (c.run (read p f) v) (c.eval f v) :=
  c.run_sim (read p f) f v (Sim p f) (Sim.pure_ p f) Sim.bind (read_sim p f)

/-- A final read at the successor of the computed index forces a comparison
if the computation has not exited already. `none` means the supplied
program did not force a failure and returned normally. -/
def run (p : Test) (c : Code 0) (f : Stream) : Option Answer :=
  match ((c.run (read p f) Fin.elim0 >>= fun i => read p f (i+1)) : M Nat).run empty with
  | .error a => some a
  | .ok _ => none

theorem through (p : Test) (c : Code 0) (f : Stream)
    (h : ∃ m, m ≤ c.eval f Fin.elim0 ∧ p (f (m+1)) (f m) ≠ 1) :
    ∃ m, run p c f = some ⟨m, stash f (m+2)⟩ ∧ First p f m := by
  unfold run
  change (∃ m, (match ((c.run (read p f) Fin.elim0 >>= fun i => read p f (i+1)) :
    M Nat).run (stash f 0) with
    | .error a => some a
    | .ok _ => none) = _ ∧ _)
  rcases run_sim p f c Fin.elim0 0 (fun i hi => by omega) with
    ⟨i,_,ok,hi⟩ | ⟨m,_,stop,first⟩
  · rw [bind_ok ok]
    rcases read_spec hi (c.eval f Fin.elim0 + 1) with ⟨_,passes⟩ | ⟨m,_,_,stop,first⟩
    · obtain ⟨k,le,bad⟩ := h
      exact False.elim (bad (passes k (by omega)))
    · exact ⟨m, by rw [stop], first⟩
  · exact ⟨m, by rw [bind_exit stop], first⟩

theorem exact_code (p : Test) (c : Code 0) (f : Stream)
    (h : p (f (c.eval f Fin.elim0 + 1)) (f (c.eval f Fin.elim0)) ≠ 1) :
    ∃ m, run p c f = some ⟨m, stash f (m+2)⟩ ∧ First p f m :=
  through p c f ⟨_,Nat.le_refl _,h⟩

theorem exact_bound (p : Test) (w : RPR 0) (f : Stream)
    (h : ∃ m, m < w.eval f Fin.elim0 ∧ First p f m) :
    ∃ m, run p w.compile f = some ⟨m, stash f (m+2)⟩ ∧ First p f m := by
  obtain ⟨m,lt,first⟩ := h
  apply through
  rw [RPR.compile_eval]
  exact ⟨m,Nat.le_of_lt lt,first.2⟩

/-- One stream suffices. Neither linearity nor correctness on other
streams is needed to force the first failed comparison on this stream. -/
theorem exact (p : Test) (w : RPR 0) (f : Stream)
    (h : p (f (w.eval f Fin.elim0 + 1)) (f (w.eval f Fin.elim0)) ≠ 1) :
    ∃ m, run p w.compile f = some ⟨m, stash f (m+2)⟩ ∧ First p f m :=
  exact_code p w.compile f (by rw [RPR.compile_eval]; exact h)

/-- Even a program with no witness theorem can only abort with a
genuine first failure and its exact saved prefix. -/
theorem sound {p : Test} {c : Code 0} {f : Stream} {a : Answer}
    (h : run p c f = some a) :
    a.store = stash f (a.index+2) ∧ First p f a.index := by
  have sim := Sim.bind (k := fun i => read p f (i+1))
    (run_sim p f c Fin.elim0) (read_sim p f _)
  unfold run at h
  rw [show empty = stash f 0 from rfl] at h
  rcases sim 0 (fun i hi => by omega) with ⟨_,_,ok,_⟩ | ⟨_,_,stop,first⟩
  · rw [ok] at h
    cases h
  · rw [stop] at h
    cases h
    exact ⟨rfl,first⟩

theorem First.unique {p : Test} {f : Stream} {m n : Nat}
    (hm : First p f m) (hn : First p f n) : m = n := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun lt => hn.2 (hm.1 n lt))
  · exact Nat.le_of_not_gt (fun lt => hm.2 (hn.1 m lt))

open OrdinalAnalysis.Chronological

abbrev edge (p : Test) (y x : Nat) := p y x = 1
abbrev History := List (Batch × List Nat)

/-- Reconstruct the single-address query transcript from the saved
replies, independently of a supplied stream or a proposed answer. -/
def record : List Nat → History
  | [] => []
  | y :: ys => record ys ++ [(one ys.length, [y])]

theorem record_entries (f : Stream) (n : Nat) :
    record (entries f n) = transcript f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [entries, record, entries_length, ih, transcript]

theorem take_transcript (f : Stream) {n m : Nat} (h : n ≤ m) :
    (transcript f m).take n = transcript f n := by
  induction m with
  | zero =>
    cases Nat.eq_zero_of_le_zero h
    rfl
  | succ m ih =>
    by_cases le : n ≤ m
    · rw [transcript, List.take_append_of_le_length (by rw [transcriptLen]; exact le)]
      exact ih le
    · have e : n = m+1 := by omega
      subst n
      exact List.take_of_length_le (by rw [transcriptLen]; exact Nat.le_refl _)

/-- The actual saved replies induce a complete trajectory of the
published single-query strategy, finishing with the identical answer. -/
theorem terminal {p : Test} {c : Code 0} {f : Stream} {a : Answer}
    (h : run p c f = some a) :
    (problem (edge p)).Reachable (strategy (edge p)) f (record a.store.stack) ∧
    strategy (edge p) (record a.store.stack) = .answer a.index := by
  obtain ⟨store,firstFail⟩ := sound h
  rw [store, stash, record_entries]
  refine ⟨reachable_until _ _ _ (fun i hi => firstFail.1 i (by omega)), ?_⟩
  rw [later]
  exact ite_eq_right firstFail.2

/-- The nodes seen up to and including the final draw. -/
def observed (p : Test) (c : Code 0) (f : Stream) (t : History) : Prop :=
  ∃ a, run p c f = some a ∧ ∃ n, n ≤ a.store.next ∧ t = (record a.store.stack).take n

/-- Fresh-query edges, read from the retained reply log of actual
executions. Private instructions and cache hits add no fresh edge. -/
def queryStep (p : Test) (c : Code 0) (u t : History) : Prop :=
  ∃ f a, run p c f = some a ∧ ∃ n, n < a.store.next ∧
    t = (record a.store.stack).take n ∧ u = (record a.store.stack).take (n+1)

abbrev Total (p : Test) (c : Code 0) :=
  ∀ f, ∃ m, run p c f = some ⟨m, stash f (m+2)⟩ ∧ First p f m

theorem observed_iff {p : Test} {c : Code 0} (w : Total p c) (f : Stream)
    (t : History) :
    observed p c f t ↔ (problem (edge p)).Reachable (strategy (edge p)) f t := by
  obtain ⟨m,h,firstFail⟩ := w f
  constructor
  · rintro ⟨a,ha,n,le,rfl⟩
    rw [h] at ha
    cases ha
    change n ≤ m+2 at le
    change (problem (edge p)).Reachable _ f ((record (entries f (m+2))).take n)
    rw [record_entries, take_transcript f le]
    exact reachable_until _ _ _ (fun i hi => firstFail.1 i (by omega))
  · intro ht
    have le : t.length ≤ m+2 := Nat.le_of_not_gt fun gt =>
      firstFail.2 (reachable_prefix_descends _ ht m gt)
    refine ⟨_,h,t.length,le,?_⟩
    change t = (record (entries f (m+2))).take t.length
    rw [record_entries, take_transcript f le]
    exact reachable_canonical _ ht

/-- Equality of child relations is stronger than agreement of the final
answers. The equality is for query edges, disregarding private work. -/
theorem queryStep_eq {p : Test} {c : Code 0} (w : Total p c) :
    queryStep p c = (problem (edge p)).step (strategy (edge p)) := by
  funext u t
  apply propext
  constructor
  · rintro ⟨f,a,ha,n,lt,rfl,rfl⟩
    obtain ⟨store,firstFail⟩ := sound ha
    rw [store] at lt ⊢
    change n < a.index+2 at lt
    simp only [stash, record_entries, take_transcript f (Nat.le_of_lt lt),
      take_transcript f (show n+1 ≤ a.index+2 by omega)]
    refine ⟨f,one n,reachable_until _ _ _ (fun i hi => firstFail.1 i (by omega)),?_,rfl⟩
    match n with
    | 0 => exact start _ f
    | 1 => exact first _ f
    | i+2 =>
      rw [later]
      exact ite_eq_left (firstFail.1 i (by omega))
  · rintro ⟨f,q,ht,hq,rfl⟩
    obtain ⟨m,h,firstFail⟩ := w f
    have le : t.length ≤ m+2 := Nat.le_of_not_gt fun gt =>
      firstFail.2 (reachable_prefix_descends _ ht m gt)
    have can := reachable_canonical _ ht
    have lt : t.length < m+2 := by
      apply Nat.lt_of_le_of_ne le
      intro bad
      have e : t.length = m+2 := bad
      rw [can,e,later,ite_eq_right firstFail.2] at hq
      cases hq
    have idx := request_index _ t hq
    subst q
    refine ⟨f,_,h,t.length,lt,?_,?_⟩
    · change t = (record (entries f (m+2))).take t.length
      rw [record_entries, take_transcript f le]
      exact can
    · change t ++ [(one t.length,[f t.length])] =
        (record (entries f (m+2))).take (t.length+1)
      rw [record_entries, take_transcript f lt, transcript]
      exact congrArg (fun xs => xs ++ [(one t.length, [f t.length])]) can

/-! ## No lookahead, even for uncertified code -/

private theorem fill_agree {p : Test} {f g : Stream} {m : Nat} (bad : First p f m)
    (agree : ∀ j, j < m+2 → f j = g j) {i : Nat} (hi : Clean p f i) (d : Nat) :
    fill p f d (stash f i) = fill p g d (stash f i) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    have le : i ≤ m+1 := Nat.le_of_not_gt (fun gt => bad.2 (hi m gt))
    rw [fill, fill, show (stash f i).next = i from rfl, ← agree i (by omega)]
    rcases push_spec hi with ⟨ok,h⟩ | ⟨_,_,stop,_⟩
    · rw [ok]
      exact ih h
    · rw [stop]

/-- A lockstep relation on two effectful programs. Successful returns
must agree on a live store, so both continuations see that same store. -/
private def Sync (p : Test) (f : Stream) (x y : M Nat) : Prop :=
  ∀ i, Clean p f i →
    (∃ a j, x.run (stash f i) = .ok (a,stash f j) ∧
            y.run (stash f i) = .ok (a,stash f j) ∧ Clean p f j) ∨
    (∃ a, x.run (stash f i) = .error a ∧ y.run (stash f i) = .error a)

private theorem Sync.pure_ (p : Test) (f : Stream) (a : Nat) :
    Sync p f (pure a) (pure a) := fun i hi => .inl ⟨a,i,rfl,rfl,hi⟩

private theorem Sync.bind {p : Test} {f : Stream} {x y : M Nat} {k l : Nat → M Nat}
    (h : Sync p f x y) (h' : ∀ a, Sync p f (k a) (l a)) :
    Sync p f (x >>= k) (y >>= l) := by
  intro i hi
  rcases h i hi with ⟨a,j,hx,hy,hj⟩ | ⟨a,hx,hy⟩
  · rw [bind_ok hx, bind_ok hy]
    exact h' a j hj
  · exact .inr ⟨a,bind_exit hx,bind_exit hy⟩

private theorem read_sync {p : Test} {f g : Stream} {m : Nat} (bad : First p f m)
    (agree : ∀ j, j < m+2 → f j = g j) (j : Nat) :
    Sync p f (read p f j) (read p g j) := by
  intro i hi
  have eq : (read p f j).run (stash f i) = (read p g j).run (stash f i) := by
    simp only [StateT.run, read, fill_agree bad agree hi]
  rw [← eq]
  rcases read_spec hi j with ⟨ok,hk⟩ | ⟨_,_,_,stop,_⟩
  · exact .inl ⟨_,_,ok,ok,hk⟩
  · exact .inr ⟨_,stop,stop⟩

private theorem code_sync {p : Test} {f g : Stream} {m : Nat} (bad : First p f m)
    (agree : ∀ j, j < m+2 → f j = g j) {n : Nat} (c : Code n) (v : Fin n → Nat) :
    Sync p f (c.run (read p f) v) (c.run (read p g) v) := by
  induction c with
  | zero | move | incr => exact Sync.pure_ _ _ _
  | read => exact read_sync bad agree _
  | store a b ha hb => exact (ha v).bind fun _ => hb _
  | loop t z b ih =>
    simp only [Code.run]
    generalize v t = count
    induction count with
    | zero => exact Sync.pure_ _ _ _
    | succ k hk => exact hk.bind fun _ => ih _

/-- Arbitrarily changing the tail after the last consumed digit does
not change the observed answer or the saved stack. This also holds
when the addressed evaluation itself would inspect that tail. -/
theorem noLookahead {p : Test} {c : Code 0} {f g : Stream} {a : Answer}
    (h : run p c f = some a) (agree : ∀ j, j < a.store.next → f j = g j) :
    run p c g = some a := by
  obtain ⟨store,bad⟩ := sound h
  rw [store] at agree
  have hs := (code_sync bad agree c Fin.elim0).bind
    (k := fun x => read p f (x+1)) (l := fun x => read p g (x+1))
    (fun x => read_sync bad agree (x+1))
  unfold run at h ⊢
  rw [show empty = stash f 0 from rfl] at h ⊢
  rcases hs 0 (fun j hj => by omega) with ⟨_,_,ok,_,_⟩ | ⟨_,hf,hg⟩
  · rw [ok] at h
    cases h
  · rw [hg, ← hf]
    exact h

end Ground.Cache
