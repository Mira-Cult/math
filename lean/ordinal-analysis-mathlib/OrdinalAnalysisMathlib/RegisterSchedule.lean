import ArithmeticCoding.PrimitiveOps
import ArithmeticCoding.RegisterCompiler
import OrdinalAnalysisMathlib.CacheService
import OrdinalAnalysisMathlib.Countdown

/-!
# Scheduled reduction of bounded register readers

Search terms · bounded repetition | countdown-instruction tree | early abort |
read cache | explicit prompt semantics | projection to free scripts

Sections 3–4 of the ground-script compiler. The tree below is a semantics for
finite register syntax. A fresh prompt is the only instruction that branches
on the stream. Private prompts carry zero for local work or the actual bound
of a loop. The command for an abort discards all remaining instructions.
-/

set_option autoImplicit false
namespace Ground.Scheduled

open Aperture.Bridge Ground.Cache
open Ground.Free (Script)

inductive Tree (A : Type) where
  | ret (x : A)
  | fail (a : Answer)
  | paid (n : Nat) (t : Tree A)
  | fresh (i : Nat) (k : Nat → Tree A)

namespace Tree
variable {A B : Type}

def bind : Tree A → (A → Tree B) → Tree B
  | .ret x, f => f x
  | .fail a, _ => .fail a
  | .paid n t, f => .paid n (t.bind f)
  | .fresh i k, f => .fresh i (fun n => (k n).bind f)

def result (f : Stream) : Tree A → Except Answer A
  | .ret x => .ok x
  | .fail a => .error a
  | .paid _ t => t.result f
  | .fresh i k => (k (f i)).result f

theorem result_bind (f : Stream) (t : Tree A) (k : A → Tree B) :
    (t.bind k).result f = (t.result f >>= fun x => (k x).result f) := by
  induction t with
  | ret | fail => rfl
  | paid _ _ h => exact h
  | fresh i _ h => exact h (f i)

/-- A finite residual program before erasure. -/
def step (f : Stream) : Tree A → Option (Nat × Tree A)
  | .ret _ | .fail _ => none
  | .paid n t => some (n,t)
  | .fresh i k => some (f i,k (f i))

def aborted : Tree A → Bool
  | .fail _ => true
  | _ => false

/-- Every branch of the execution tree fits its selected free-script child.
A failure may occur with an arbitrary discarded suffix. -/
inductive Fits : Tree A → Free.State → Prop where
  | ret (x : A) : Fits (.ret x) []
  | fail (a : Answer) (s : Free.State) : Fits (.fail a) s
  | paid {a k n t} : Fits t (Free.next a k n) → Fits (.paid n t) (a :: k)
  | fresh {a k i g} : (∀ n, Fits (g n) (Free.next a k n)) → Fits (.fresh i g) (a :: k)

theorem next_append (a : Script) (k l : Free.State) (n : Nat) :
    Free.next a (k ++ l) n = Free.next a k n ++ l := by
  induction a generalizing k with
  | tick => rfl
  | seq _ _ h _ => exact h (_ :: k)
  | loop => simp [Free.next]

theorem Fits.append {t : Tree A} {g : A → Tree B} {k l : Free.State}
    (h : t.Fits k) (h' : ∀ x, (g x).Fits l) : (t.bind g).Fits (k ++ l) := by
  induction h with
  | ret x => exact h' x
  | fail => exact .fail _ _
  | paid _ ih =>
    apply Fits.paid
    erw [next_append]
    exact ih
  | fresh _ ih =>
    apply Fits.fresh
    intro n
    erw [next_append]
    exact ih n

theorem Fits.seq {t : Tree A} {g : A → Tree B} {a b : Script}
    (h : t.Fits [a]) (h' : ∀ x, (g x).Fits [b]) : (t.bind g).Fits [.seq a b] := by
  have hs : (t.bind g).Fits [a,b] := h.append h'
  generalize t.bind g = z at hs ⊢
  cases hs with
  | fail => exact .fail _ _
  | paid h => exact .paid h
  | fresh h => exact .fresh h

def times (x : A) (b : Nat → A → Tree A) : Nat → Tree A
  | 0 => .ret x
  | n+1 => (times x b n).bind (b n)

def loop (x : A) (b : Nat → A → Tree A) (n : Nat) : Tree A :=
  .paid n (times x b n)

theorem Fits.loop {b : Nat → A → Tree A} {s : Script} (hb : ∀ i x, (b i x).Fits [s])
    (x : A) (n : Nat) : (Tree.loop x b n).Fits [.loop s] := by
  apply Fits.paid
  rw [Free.next, List.append_nil]
  induction n with
  | zero => exact .ret _
  | succ n ih =>
    rw [List.replicate_succ']
    exact ih.append (hb n)

end Tree

/-- The residual shape is a checkable annotation on the executable tree. -/
structure Board (A : Type) where
  tree : Tree A
  todo : Free.State
  fits : tree.Fits todo

namespace Board
variable {A : Type}

def shape (s : Board A) : Free.State :=
  if s.tree.aborted then [] else s.todo

/-- A step is computed without consulting the annotation. Only the child
annotation is updated using the selected digit. -/
def move (n : Nat) (t s : Board A) : Prop :=
  (∃ f : Stream, s.tree.step f = some (n,t.tree)) ∧
  ∃ a k, s.todo = a :: k ∧ t.todo = Free.next a k n

theorem realize {s : Board A} {n : Nat} {t : Tree A} {f : Stream}
    (e : s.tree.step f = some (n,t)) :
    ∃ u : Board A, u.tree = t ∧ move n u s := by
  obtain ⟨p,k,h⟩ := s
  change p.step f = some (n,t) at e
  cases h with
  | ret | fail => cases e
  | @paid a k i q hh =>
    cases e
    exact ⟨⟨_, _, hh⟩, rfl, ⟨f,rfl⟩,a,k,rfl,rfl⟩
  | @fresh a k i q hh =>
    cases e
    exact ⟨⟨_, _, hh (f i)⟩, rfl, ⟨f,rfl⟩,a,k,rfl,rfl⟩

def schedule (A : Type) : Countdown.Schedule (Board A) where
  shape := shape
  move := move
  projects := by
    rintro n t s ⟨⟨f,e⟩, a,k,hk,ht⟩
    have h : s.tree.aborted = false := by
      cases hq : s.tree <;> rw [hq] at e <;> first | rfl | cases e
    exact ⟨a,k,by simp [shape, h, hk],by unfold shape; split <;> simp [ht]⟩
  progress := by
    intro s h
    obtain ⟨n,t,e⟩ : ∃ n t, s.tree.step (fun _ => 0) = some (n,t) := by
      obtain ⟨x,k,hx⟩ := s
      cases hx with
      | ret | fail => exact (h rfl).elim
      | paid | fresh => exact ⟨_,_,rfl⟩
    obtain ⟨q,_,hq⟩ := realize e
    exact ⟨n,q,hq⟩

end Board

/-! ## Compositional expansion of register instructions -/

abbrev Run := Tree (Nat × Store)
abbrev Service := Nat → Store → Run

def skeleton (r : Script) {n : Nat} : Code n → Script
  | .zero | .move _ | .incr _ => .tick
  | .read _ => r
  | .store a b => .seq (skeleton r a) (skeleton r b)
  | .loop _ _ b => .loop (skeleton r b)

def execute (svc : Service) {n : Nat} (c : Code n) (v : Fin n → Nat) (s : Store) : Run :=
  match c with
  | .zero => .paid 0 (.ret (0,s))
  | .move i => .paid 0 (.ret (v i,s))
  | .incr i => .paid 0 (.ret (v i + 1,s))
  | .read i => svc (v i) s
  | .store a b => (execute svc a v s).bind (fun z => execute svc b (cons z.1 v) z.2)
  | .loop t z b =>
      Tree.loop (v z,s) (fun i w => execute svc b (cons w.1 (cons i v)) w.2) (v t)

theorem execute_fits {svc : Service} {r : Script} (h : ∀ i s, (svc i s).Fits [r])
    {n : Nat} (c : Code n) (v : Fin n → Nat) (s : Store) :
    (execute svc c v s).Fits [skeleton r c] := by
  induction c generalizing s with
  | zero | move | incr => exact .paid (.ret _)
  | read => exact h _ _
  | store _ _ ih jh => exact (ih v s).seq fun _ => jh _ _
  | loop _ _ _ ih => exact .loop (fun _ _ => ih _ _) _ _

theorem execute_result {svc : Service} (f : Stream) {read : Nat → M Nat}
    (h : ∀ i s, (svc i s).result f = (read i).run s)
    {n : Nat} (c : Code n) (v : Fin n → Nat) (s : Store) :
    (execute svc c v s).result f = (c.run read v).run s := by
  induction c generalizing s with
  | zero | move | incr => rfl
  | read => exact h _ _
  | store _ _ ih jh =>
    rw [execute, Tree.result_bind, ih]
    simp only [jh]
    rfl
  | loop t z b ih =>
    simp only [Code.run, execute, Tree.loop, Tree.result]
    generalize v t = m
    induction m with
    | zero => rfl
    | succ i hi =>
      rw [Tree.times, Tree.result_bind, hi]
      simp only [ih]
      rfl

/-- Internal numerical operations are compiled as ordinary register code.
The zero-valued auxiliary service never reads a stream digit. -/
def localService : Service := fun _ s => .paid 0 (.ret (0,s))

def numeric {n : Nat} (p : PR n) (v : Fin n → Nat) (s : Store) : Run :=
  execute localService (RPR.embed p).compile v s

def cost {n : Nat} (p : PR n) := skeleton .tick (RPR.embed p).compile

theorem numeric_fits {n : Nat} (p : PR n) (v : Fin n → Nat) (s : Store) :
    (numeric p v s).Fits [cost p] :=
  execute_fits (fun _ _ => .paid (.ret _)) _ _ _

theorem numeric_result {n : Nat} (p : PR n) (v : Fin n → Nat) (s : Store) (f : Stream) :
    (numeric p v s).result f = .ok (p.eval v, s) := by
  unfold numeric
  rw [execute_result (read := fun _ => pure 0) f (fun _ _ => rfl), RPR.run_embed]
  rfl


/-! ## The two bounded loops of the read protocol -/

namespace Tree
variable {A : Type}

def one (x : A) : Tree A := .paid 0 (.ret x)

theorem one_fits (x : A) : (one x).Fits [.tick] := .paid (.ret _)

/-- Iteration of a fixed body without a loop index. This front-unfolding
form is convenient for early exit during cache extension. -/
def copies (b : A → Tree A) : Nat → A → Tree A
  | 0, x => .ret x
  | n+1, x => (b x).bind (copies b n)

theorem copies_fit {b : A → Tree A} {a : Script} (h : ∀ x, (b x).Fits [a])
    (n : Nat) (x : A) : (paid n (copies b n x)).Fits [.loop a] := by
  apply Fits.paid
  rw [Free.next, List.append_nil]
  induction n generalizing x with
  | zero => exact .ret _
  | succ n ih =>
    rw [List.replicate_succ]
    exact (h x).append ih

def fromResult : Except Answer A → Tree A
  | .ok x => .ret x
  | .error a => .fail a

theorem fromResult_fits (x : Except Answer A) : (fromResult x).Fits [] := by
  cases x with
  | ok => exact .ret _
  | error => exact .fail _ _

theorem result_fromResult (x : Except Answer A) (f : Stream) :
    (fromResult x).result f = x := by cases x <;> rfl

end Tree

def reply (i : Nat) : Tree Nat := .fresh i .ret

theorem reply_fits (i : Nat) : (reply i).Fits [.tick] := .fresh fun _ => .ret _

/-- The same predicate code runs with a zero predecessor on the first
draw. The empty-stack case of push ignores the value of this test. -/
def extend (p : PR 2) (s : Store) : Tree Store :=
  (reply s.next).bind fun y =>
    (numeric p (cons y (cons (s.stack.headD 0) Fin.elim0)) s).bind fun z =>
      .paid 0 (.fromResult (push (fun _ _ => z.1) z.2 y))

def extension (p : PR 2) : Script := .seq .tick (.seq (cost p) .tick)

theorem extend_fits (p : PR 2) (s : Store) : (extend p s).Fits [extension p] :=
  (reply_fits _).seq fun _ =>
    (numeric_fits ..).seq fun _ => .paid (Tree.fromResult_fits _)

theorem extend_result (p : PR 2) (s : Store) (f : Stream) :
    (extend p s).result f = push (test p) s (f s.next) := by
  rw [extend, Tree.result_bind]
  change ((numeric _ _ _).bind _).result f = _
  rw [Tree.result_bind, numeric_result]
  change (Tree.fromResult (push _ s _)).result f = _
  rw [Tree.result_fromResult]
  cases s with
  | mk i xs => cases xs <;> rfl


theorem fill_result (p : PR 2) (s : Store) (f : Stream) (d : Nat) :
    (Tree.copies (extend p) d s).result f = fill (test p) f d s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [Tree.copies, Tree.result_bind, extend_result, fill]
    cases push (test p) s (f s.next) with
    | error => rfl
    | ok => exact ih _

def pop (xs : List Nat) := Tree.one xs.tail

theorem pop_result (xs : List Nat) (f : Stream) (d : Nat) :
    (Tree.copies pop d xs).result f = .ok (xs.drop d) := by
  induction d generalizing xs with
  | zero => rfl
  | succ d ih =>
    rw [Tree.copies, Tree.result_bind]
    change (Tree.copies pop d xs.tail).result f = _
    rw [ih]
    cases xs <;> simp

open Aperture.Code (minus runMinus)

/-- The bounded-loop register implementation of an addressed read.
Compute both truncated differences by closed numerical programs.
The pop loop receives a copy of the post-fill stack. -/
def service (p : PR 2) (j : Nat) (s : Store) : Run :=
  (Tree.one (j+1)).bind fun j' =>
    (numeric minus (cons s.next (cons j' Fin.elim0)) s).bind fun u =>
      (Tree.paid u.1 (Tree.copies (extend p) u.1 u.2)).bind fun t =>
        (numeric minus (cons j' (cons t.next Fin.elim0)) t).bind fun v =>
          (Tree.paid v.1 (Tree.copies pop v.1 v.2.stack)).bind fun xs =>
            Tree.one (xs.headD 0, v.2)

def readScript (p : PR 2) : Script :=
  .seq .tick (.seq (cost minus) (.seq (.loop (extension p))
    (.seq (cost minus) (.seq (.loop .tick) .tick))))

theorem service_fits (p : PR 2) (j : Nat) (s : Store) :
    (service p j s).Fits [readScript p] :=
  (Tree.one_fits _).seq fun _ =>
    (numeric_fits ..).seq fun _ =>
      (Tree.copies_fit (extend_fits p) ..).seq fun _ =>
        (numeric_fits ..).seq fun _ =>
          (Tree.copies_fit (fun _ => Tree.one_fits _) ..).seq fun _ =>
            Tree.one_fits _

theorem service_result (p : PR 2) (f : Stream) (j : Nat) (s : Store) :
    (service p j s).result f = (read (test p) f j).run s := by
  simp only [service, Tree.result_bind, Tree.one, Tree.result, numeric_result,
    fill_result, pop_result]
  change (fill (test p) f (test minus s.next (j+1)) s >>= fun t =>
    Except.ok ((t.stack.drop (test minus (j+1) t.next)).headD 0, t)) = _
  simp only [runMinus, StateT.run, Cache.read]
  cases fill (test p) f (j+1-s.next) s <;> rfl


/-! ## Installed reader and its operational guarantee -/

def launch (p : PR 2) (c : Code 0) : Board (Nat × Store) where
  tree := (execute (service p) c Fin.elim0 empty).bind fun z =>
    (Tree.one (z.1 + 1)).bind fun i => service p i z.2
  todo := [.seq (skeleton (readScript p) c) (.seq .tick (readScript p))]
  fits := (execute_fits (service_fits p) ..).seq fun _ =>
    (Tree.one_fits _).seq fun _ => service_fits ..

theorem launch_result (p : PR 2) (c : Code 0) (f : Stream) :
    (launch p c).tree.result f =
      ((c.run (Cache.read (test p) f) Fin.elim0 >>= fun i =>
        Cache.read (test p) f (i+1)) : M Nat).run empty := by
  simp only [launch, Tree.result_bind, execute_result f (service_result p f), Tree.one,
    Tree.result, service_result]
  rfl

theorem launch_run (p : PR 2) (c : Code 0) (f : Stream) (a : Answer) :
    (launch p c).tree.result f = .error a ↔ run (test p) c f = some a := by
  rw [launch_result, run]
  cases ((c.run (Cache.read (test p) f) Fin.elim0 >>= fun i =>
      Cache.read (test p) f (i+1)) : M Nat).run empty <;> simp

open Ordinal

/-- Both rank bounds refer to the actual scheduled prompts and their
digit-dependent delays, including the initial finite startup. -/
theorem launch_bounds (p : PR 2) (c : Code 0) (startup : Nat) :
    let P := Board.schedule (Nat × Store)
    let x := Countdown.Schedule.launch (launch p c) startup
    P.promptRank (launch p c) ≤ P.rank x ∧ P.rank x < ω ^ ω :=
  let P := Board.schedule (Nat × Store)
  let x := Countdown.Schedule.launch (launch p c) startup
  ⟨(P.bounds x).1, lt_of_le_of_lt (P.bounds x).2 (P.bounded x)⟩


namespace Board
variable {A : Type}

abbrev State (A : Type) := Countdown.Schedule.State (Board A)

/-- Restrict the countdown machine to a fixed input stream. -/
def follows (f : Stream) (y x : State A) : Prop :=
  (schedule A).Step y x ∧
    (x.2 = 0 → x.1.1.tree.step f = some (y.1.2,y.1.1.tree))

theorem follows_result {f : Stream} {y x : State A} (h : follows f y x) :
    x.1.1.tree.result f = y.1.1.tree.result f := by
  rcases x with ⟨⟨s,r⟩,k⟩
  cases k with
  | succ k =>
    have hy := ((schedule A).forced (s,r) k y).mp h.1
    subst y
    rfl
  | zero =>
    have e : s.tree.step f = some (y.1.2, y.1.1.tree) := h.2 rfl
    change s.tree.result f = _
    cases ht : s.tree <;> rw [ht] at e <;> simp only [Tree.step, Option.some.injEq,
      Prod.mk.injEq, reduceCtorEq] at e
    · rw [← e.2]
      rfl
    · rw [← e.2]
      rfl

theorem follows_progress (f : Stream) {x : State A} (h : ∃ y, (schedule A).Step y x) :
    ∃ y, follows f y x := by
  rcases x with ⟨⟨s,r⟩,k⟩
  cases k with
  | succ k => exact ⟨_, .tick _ _, by simp⟩
  | zero =>
    obtain ⟨u,hu⟩ := h
    have hmove : move u.1.2 u.1.1 s := (((schedule A).prompt_iff _ _).mp hu).1
    obtain ⟨g,hg⟩ := hmove.1
    obtain ⟨n,t,e⟩ : ∃ n t, s.tree.step f = some (n,t) := by
      cases he : s.tree <;> rw [he] at hg <;> first | exact ⟨_,_,rfl⟩ | cases hg
    obtain ⟨q,eq,hq⟩ := realize e
    exact ⟨_,(schedule A).prompt r hq,fun _ => by change s.tree.step f = some (n,q.tree); rw [eq,e]⟩

theorem reaches (f : Stream) (x : State A) :
    ∃ y, Relation.ReflTransGen (follows f) y x ∧ ¬ ∃ z, (schedule A).Step z y := by
  induction x using (schedule A).wf.induction with
  | h x ih =>
    by_cases h : ∃ y, (schedule A).Step y x
    · obtain ⟨u,hu⟩ := follows_progress f h
      obtain ⟨y,path,done⟩ := ih u hu.1
      exact ⟨y,path.tail hu,done⟩
    · exact ⟨x,.refl,h⟩

theorem terminalResult {f : Stream} {y x : State A}
    (path : Relation.ReflTransGen (follows f) y x)
    (done : ¬ ∃ z, (schedule A).Step z y) :
    y.1.1.tree = Tree.fromResult (x.1.1.tree.result f) := by
  have eq : x.1.1.tree.result f = y.1.1.tree.result f := by
    induction path with
    | refl => rfl
    | tail _ h ih => exact (follows_result h).trans ih
  rw [eq]
  have hs : y.1.1.shape = [] := (((schedule A).terminal_iff y).mp done).1
  generalize y.1.1 = b at hs ⊢
  obtain ⟨p,k,h⟩ := b
  cases h with
  | ret | fail => rfl
  | paid | fresh => cases hs

end Board

/-- Existence and uniqueness of the terminal observation, including the
exact consumed prefix. The delays in this statement are individual steps. -/
def Executes (p : PR 2) (c : Code 0) (f : Stream) (startup : Nat) : Prop :=
    let P := Board.schedule (Nat × Store)
    let x := Countdown.Schedule.launch (launch p c) startup
    (∃ y, Relation.ReflTransGen (Board.follows f) y x ∧ ¬ ∃ z, P.Step z y) ∧
    ∃ m, First (test p) f m ∧
      ∀ y, Relation.ReflTransGen (Board.follows f) y x → (¬ ∃ z, P.Step z y) →
        y.1.1.tree = .fail ⟨m,stash f (m+2)⟩

theorem executes (p : PR 2) (c : Code 0) (f : Stream) (startup : Nat)
    (h : ∃ m, run (test p) c f = some ⟨m, stash f (m+2)⟩ ∧ First (test p) f m) :
    Executes p c f startup := by
  obtain ⟨m,run,first⟩ := h
  refine ⟨Board.reaches f _,m,first,?_⟩
  intro y path done
  rw [Board.terminalResult path done]
  change Tree.fromResult ((launch p c).tree.result f) = _
  rw [(launch_run ..).mpr run]
  rfl

/-- One stream is enough. No uniform termination premise is used. -/
theorem firstFailure (p : PR 2) (w : RPR 0) (f : Stream) (startup : Nat)
    (h : test p (f (w.eval f Fin.elim0 + 1)) (f (w.eval f Fin.elim0)) ≠ 1) :
    Executes p w.compile f startup :=
  executes p w.compile f startup (Cache.exact (test p) w f h)


/-! ## Chronological ports

The cache correctness proof describes the final store. This separate
invariant counts actual fresh prompts, including every branch on every
natural reply. It rules out implementations that silently reread a digit.
-/

namespace Tree
variable {A B : Type}

def tracks (port : A → Nat) : Tree A → Nat → Prop
  | .ret x, n => port x = n
  | .fail a, n => a.store.next = n
  | .paid _ t, n => t.tracks port n
  | .fresh i g, n => i = n ∧ ∀ y, (g y).tracks port (n+1)

theorem tracks_bind {i : Nat} {port : A → Nat} {next : B → Nat}
    {t : Tree A} {k : A → Tree B}
    (h : t.tracks port i) (h' : ∀ x, (k x).tracks next (port x)) :
    (t.bind k).tracks next i := by
  induction t generalizing i with
  | ret x =>
    change port x = i at h
    exact h ▸ h' x
  | fail => exact h
  | paid _ _ ih => exact ih h
  | fresh j g ih => exact ⟨h.1,fun y => ih y (h.2 y)⟩

theorem tracks_copies {port : A → Nat} {b : A → Tree A}
    (h : ∀ x, (b x).tracks port (port x)) (n : Nat) (x : A) :
    (copies b n x).tracks port (port x) := by
  induction n generalizing x with
  | zero => exact Eq.refl _
  | succ n ih => exact tracks_bind (h x) ih

end Tree

def portAfter (d : Nat) (x : Nat × Store) := x.2.next + d

abbrev port := portAfter 0

theorem execute_tracks (d : Nat) {svc : Service} (h : ∀ i s, (svc i s).tracks (portAfter d) (s.next + d))
    {n : Nat} (c : Code n) (v : Fin n → Nat) (s : Store) :
    (execute svc c v s).tracks (portAfter d) (s.next + d) := by
  induction c generalizing s with
  | zero | move | incr => exact Eq.refl _
  | read => exact h _ _
  | store _ _ ih jh => exact Tree.tracks_bind (ih v s) fun _ => jh _ _
  | loop t z b ih =>
    simp only [execute, Tree.loop, Tree.tracks]
    generalize v t = n
    induction n with
    | zero => exact Eq.refl _
    | succ i hi => exact Tree.tracks_bind hi fun _ => ih _ _

theorem numeric_tracks (d : Nat) {n : Nat} (p : PR n) (v : Fin n → Nat) (s : Store) :
    (numeric p v s).tracks (portAfter d) (s.next + d) :=
  execute_tracks d (svc := localService) (fun _ _ => Eq.refl _) ..

theorem extend_tracks (p : PR 2) (s : Store) :
    (extend p s).tracks Store.next s.next := by
  simp only [extend,reply,Tree.bind,Tree.tracks]
  refine ⟨True.intro,?_⟩
  intro y
  refine Tree.tracks_bind (numeric_tracks 1 ..) ?_
  intro z
  simp only [Tree.tracks,push]
  split
  · rfl
  · split <;> rfl


theorem service_tracks (p : PR 2) (j : Nat) (s : Store) :
    (service p j s).tracks port s.next := by
  unfold service
  refine Tree.tracks_bind (port := fun _ => s.next) ?_ ?_
  · rfl
  intro j'
  apply Tree.tracks_bind (numeric_tracks 0 ..)
  intro u
  apply Tree.tracks_bind (Tree.tracks_copies (extend_tracks p) _ _)
  intro t
  apply Tree.tracks_bind (numeric_tracks 0 ..)
  intro v
  apply Tree.tracks_bind (Tree.tracks_copies (port := fun _ => port v)
    (b := pop) (fun _ => Eq.refl _) _ _)
  exact fun _ => Eq.refl _

theorem launch_tracks (p : PR 2) (c : Code 0) : (launch p c).tree.tracks port 0 := by
  apply Tree.tracks_bind (execute_tracks 0 (service_tracks p) ..)
  intro z
  refine Tree.tracks_bind (port := fun _ => port z) ?_ ?_
  · rfl
  exact fun _ => service_tracks ..

/-- Count prompts on the actual trace. A countdown tick never reads. -/
def consumes (x : Board.State (Nat × Store)) : Nat :=
  match x.2, x.1.1.tree with
  | 0, .fresh _ _ => 1
  | _, _ => 0

theorem step_tracks {x y : Board.State (Nat × Store)} {i : Nat}
    (h : (Board.schedule (Nat × Store)).Step y x)
    (hc : x.1.1.tree.tracks port i) :
    y.1.1.tree.tracks port (i + consumes x) := by
  rcases x with ⟨⟨s,r⟩,k⟩
  cases k with
  | succ k =>
    have hy := ((Board.schedule _).forced (s,r) k y).mp h
    subst y
    exact hc
  | zero =>
    have move : Board.move y.1.2 y.1.1 s :=
      (((Board.schedule _).prompt_iff _ _).mp h).1
    obtain ⟨f,e⟩ := move.1
    change s.tree.tracks _ _ at hc
    unfold consumes
    change y.1.1.tree.tracks _ (i + match 0, s.tree with
      | 0, .fresh _ _ => 1
      | _, _ => 0)
    cases ht : s.tree <;> rw [ht] at e hc <;>
      simp only [Tree.step, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e
    · rw [←e.2]
      exact hc
    · rw [←e.2]
      exact hc.2 _


abbrev Machine := Board.State (Nat × Store)

/-- Number of actual fresh reads along an execution from the installed
program. The definition does not inspect cache contents. -/
inductive Reads (p : PR 2) (c : Code 0) : Machine → Nat → Prop where
  | start (startup : Nat) :
      Reads p c (Countdown.Schedule.launch (launch p c) startup) 0
  | step {x y i} : Reads p c x i → (Board.schedule (Nat × Store)).Step y x →
      Reads p c y (i + consumes x)

namespace Reads
variable {p : PR 2} {c : Code 0} {x : Machine} {i : Nat}

theorem tracks (h : Reads p c x i) : x.1.1.tree.tracks port i := by
  induction h with
  | start => exact launch_tracks p c
  | step _ e ih => exact step_tracks e ih

/-- Every pending ask is for the exact next digit, and every possible
reply really has a countdown successor at that digit. -/
theorem prompt (h : Reads p c x i) (ready : x.2 = 0) {j : Nat} {k : Nat → Run}
    (ask : x.1.1.tree = .fresh j k) :
    j = i ∧ ∀ n : Nat, ∃ y, (Board.schedule (Nat × Store)).Step y x ∧
      y.1.1.tree = k n ∧ y.1.2 = n ∧ Reads p c y (i+1) := by
  have ht := h.tracks
  rw [ask] at ht
  refine ⟨ht.1, ?_⟩
  intro n
  obtain ⟨q,e,m⟩ := Board.realize (s := x.1.1) (f := fun _ => n)
    (t := k n) (n := n) (by rw [ask]; rfl)
  let y := ((q,n),n+1)
  have edge : (Board.schedule (Nat × Store)).Step y x := by
    have hx : (x.1,0) = x := Prod.ext rfl ready.symm
    exact hx ▸ ((Board.schedule _).prompt_iff x.1 y).mpr ⟨m,rfl⟩
  exact ⟨y,edge,e,rfl, by simpa only [consumes,ready,ask] using h.step edge⟩

theorem exit {m : Nat} {f : Stream} (h : Reads p c x i)
    (out : x.1.1.tree = .fail ⟨m,stash f (m+2)⟩) : i = m+2 := by
  have ht := h.tracks
  rw [out] at ht
  exact Eq.symm ht

theorem count {y : Machine} {f : Stream} (h : Reads p c x i)
    (path : Relation.ReflTransGen (Board.follows f) y x) :
    ∃ j, Reads p c y j := by
  induction path generalizing i with
  | refl => exact ⟨i,h⟩
  | tail _ e ih => exact ih (h.step e.1)


private theorem assigns {y : Machine} (h : Reads p c x i)
    (e : (Board.schedule (Nat × Store)).Step y x) (f : Stream)
    (agree : consumes x = 1 → f i = y.1.2) : Board.follows f y x := by
  refine ⟨e,?_⟩
  intro ready
  have ez : (Board.schedule (Nat × Store)).Step y (x.1,0) := by
    rw [show (x.1,0) = x from Prod.ext rfl ready.symm]
    exact e
  have mv : Board.move y.1.2 y.1.1 x.1.1 :=
    (((Board.schedule _).prompt_iff _ _).mp ez).1
  obtain ⟨g,hg⟩ := mv.1
  have ht := h.tracks
  cases ha : x.1.1.tree with
  | ret | fail => rw [ha] at hg; cases hg
  | paid => rw [ha] at hg; exact hg
  | fresh j k =>
    rw [ha] at ht hg
    have ji : j = i := ht.1
    have en := agree (by simp only [consumes,ready,ha])
    have eq : f j = g j := by
      exact (congrArg f ji).trans (en.trans (congrArg Prod.fst (Option.some.inj hg)).symm)
    rw [Tree.step,eq]
    exact hg

/-- An arbitrary finite execution determines a compatible stream prefix.
All extensions of this prefix replay the entire path. In particular allowing
a separate reply at each prompt cannot introduce an inconsistent reread. -/
theorem replay (h : Reads p c x i) :
    ∃ (startup : Nat) (g : Stream), ∀ f : Stream, (∀ j < i, f j = g j) →
      Relation.ReflTransGen (Board.follows f) x
        (Countdown.Schedule.launch (launch p c) startup) := by
  induction h with
  | start startup => exact ⟨startup, fun _ => 0, fun _ _ => .refl⟩
  | @step x y i h e ih =>
    obtain ⟨startup,g,hg⟩ := ih
    refine ⟨startup,(fun j => if j = i then y.1.2 else g j),?_⟩
    intro f matchPrefix
    have path := hg f (fun j hji =>
      (matchPrefix j (by omega)).trans (ite_eq_right (Nat.ne_of_lt hji)))
    have en : consumes x = 1 → f i = y.1.2 :=
      fun hc => (matchPrefix i (by omega)).trans (ite_eq_left rfl)
    exact path.head (h.assigns e f en)

/-- Uniform correctness of the register reader therefore covers arbitrary
choices of replies, quantified over all terminal countdown executions. -/
theorem allTerminal (total : Total (test p) c) (h : Reads p c x i)
    (done : ¬ ∃ y, (Board.schedule (Nat × Store)).Step y x) :
    ∃ f m, First (test p) f m ∧ x.1.1.tree = .fail ⟨m,stash f (m+2)⟩ ∧ i = m+2 := by
  obtain ⟨startup,f,path⟩ := h.replay
  obtain ⟨m,first,out⟩ := (executes p c f startup (total f)).2
  have hx := out x (path f (fun _ _ => rfl)) done
  exact ⟨f,m,first,hx,h.exit hx⟩

end Reads

/-- The initial free-script annotation is genuinely present even for a
zero-iteration loop or a program which takes the first available exit. -/
theorem startsPaid (p : PR 2) {n : Nat} (c : Code n) (v : Fin n → Nat) (s : Store) :
    ∃ d t, execute (service p) c v s = .paid d t := by
  induction c generalizing s with
  | zero | incr | move | read | loop => exact ⟨_,_,rfl⟩
  | store a b ih _ =>
    obtain ⟨d,t,h⟩ := ih v s
    rw [execute,h]
    exact ⟨_,_,rfl⟩

def installedScript (p : PR 2) (c : Code 0) : Script :=
  .seq (skeleton (readScript p) c) (.seq .tick (readScript p))

theorem launchShape (p : PR 2) (c : Code 0) :
    (launch p c).shape = [installedScript p c] := by
  obtain ⟨d,t,h⟩ := startsPaid p c Fin.elim0 empty
  simp only [Board.shape,launch,h,Tree.bind,Tree.aborted,Bool.false_eq_true,
    ite_false,installedScript]

/-- The depth counts all expanded numerical programs and the two loops
in each cache service. Finite startup does not affect this bound. -/
theorem depthBound (p : PR 2) (c : Code 0) (startup : Nat) :
    let P := Board.schedule (Nat × Store)
    let x := Countdown.Schedule.launch (launch p c) startup
    P.rank x < ω ^ ((Free.depth (installedScript p c) : Ordinal) + 1 + 1) :=
  let P := Board.schedule (Nat × Store)
  let x := Countdown.Schedule.launch (launch p c) startup
  lt_of_le_of_lt (P.bounds x).2 (P.depthBound (s := launch p c) (launchShape p c) startup)

end Ground.Scheduled
