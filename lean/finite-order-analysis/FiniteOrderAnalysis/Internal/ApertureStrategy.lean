import GradedClocks.Internal.ApertureAddressed

/-! From deterministic, pointwise terminating strategies to consistent
round trees. Finite private work between rounds is folded into act. -/
namespace Aperture.Batch
open Tree

inductive Action (S : Type) where
  | done (value : Nat)
  | round (B : History) (next : List Nat → S)

structure Strategy where
  S : Type
  start : S
  act : S → Action S

namespace Strategy
variable (M : Strategy)

inductive Returns (f : Oracle) : M.S → Nat → Prop where
  | done {s v} : M.act s = .done v → Returns f s v
  | round {s B next v} : M.act s = .round B next →
      Returns f (next (B.map f)) v → Returns f s v

def Correct (goal : Task) := ∀ f, M.Returns f M.start (goal f)

structure World where
  state : M.S
  known : History
  data : Oracle

def init : M.World := ⟨M.start,[],fun _ => 0⟩

def update (w : M.World) (B : History) (g : Oracle) : Oracle :=
  fun i => if i ∈ B then extend w.known w.data g i else w.data i

def advance (w : M.World) (B : History) (next : List Nat → M.S) (g : Oracle) : M.World :=
  ⟨next (B.map (extend w.known w.data g)),B ++ w.known,M.update w B g⟩

inductive Child : M.World → M.World → Prop where
  | step {w B next} (e : M.act w.state = .round B next) (g) :
      Child (M.advance w B next g) w

theorem grow {v w : M.World} (e : M.Child v w) {i} (hi : i ∈ w.known) :
    i ∈ v.known ∧ v.data i = w.data i := by
  cases e
  simp [advance,update,extend,hi]

theorem stored (w : M.World) (B : History) (g : Oracle) :
    Agrees (B ++ w.known) (M.update w B g) (extend w.known w.data g) := by
  intro i hi
  rcases List.mem_append.mp hi with h|h <;> simp [update,h,extend]

theorem answers {B : History} {f g : Oracle} (h : Agrees B f g) : B.map f = B.map g :=
  List.map_congr_left h

theorem advanceEq (w : M.World) (B : History) (next : List Nat → M.S) (g h : Oracle)
    (same : Agrees B (extend w.known w.data g) (extend w.known w.data h)) :
    M.advance w B next g = M.advance w B next h := by
  unfold advance
  rw [answers same]
  congr 1
  funext i
  unfold update
  split
  · exact same _ ‹_›
  · rfl

theorem glue (w : Nat → M.World) (path : ∀ n, M.Child (w (n+1)) (w n)) :
    ∃ F : Oracle, ∀ n, Agrees (w n).known (w n).data F := by
  classical
  have later {i n m : Nat} (e : n ≤ m) (hi : i ∈ (w n).known) :
      i ∈ (w m).known ∧ (w m).data i = (w n).data i := by
    induction e with
    | refl => exact ⟨hi,rfl⟩
    | step e ih =>
      obtain ⟨mem,eq⟩ := M.grow (path _) ih.1
      exact ⟨mem,eq.trans ih.2⟩
  refine ⟨fun i => if h : ∃ m, i ∈ (w m).known then (w h.choose).data i else 0,?_⟩
  intro n i hi
  dsimp
  split
  next h =>
    have l := later (Nat.le_max_left n h.choose) hi
    have r := later (Nat.le_max_right n h.choose) h.choose_spec
    exact l.2.symm.trans r.2
  next h => exact False.elim (h ⟨n,hi⟩)

theorem follows {w v : M.World} {F : Oracle} {B next}
    (e : M.Child v w) (known : Agrees v.known v.data F)
    (act : M.act w.state = .round B next) :
    v.state = next (B.map F) := by
  cases e with
  | @step _ b k step g =>
    rw [act] at step
    cases step
    change next _ = _
    congr 1
    apply answers
    intro i hi
    have q := List.mem_append_left w.known hi
    exact ((M.stored w B g) i q).symm.trans (known i q)

theorem accessible {goal} (correct : M.Correct goal) : Acc M.Child M.init := by
  apply Classical.byContradiction
  intro bad
  let Stuck := {x // ¬Acc M.Child x}
  have move (x : Stuck) : ∃ y : Stuck, M.Child y.val x.val := by
    apply Classical.byContradiction
    intro impossible
    apply x.property
    constructor
    intro y e
    exact Classical.byContradiction fun h => impossible ⟨⟨y,h⟩,e⟩
  let seq : Nat → Stuck := Nat.rec ⟨M.init,bad⟩ fun _ x => Classical.choose (move x)
  let w := fun n => (seq n).val
  have path (n) : M.Child (w (n+1)) (w n) := Classical.choose_spec (move (seq n))
  obtain ⟨F,known⟩ := M.glue w path
  suffices ∀ {s z}, M.Returns F s z → ∀ n, s ≠ (w n).state from
    this (correct F) 0 rfl
  intro s z h
  induction h with
  | done a =>
    intro n eq
    rw [eq] at a
    have e := path n
    generalize w n = u at a e
    generalize w (n+1) = v at e
    cases e with
    | step act _ => rw [act] at a; contradiction
  | round a _ ih =>
    intro n eq
    rw [eq] at a
    exact ih (n+1) (M.follows (path n) (known (n+1)) a).symm

noncomputable def rounds (w : M.World) (a : Acc M.Child w) : Tree Oracle :=
  Acc.rec (motive := fun _ _ => Tree Oracle) (fun w _ ih =>
    match e : M.act w.state with
    | .done _ => .leaf
    | .round _ _ => .node fun g => ih _ (.step e g)) a

theorem unfoldRounds (w : M.World) (a : Acc M.Child w) :
    M.rounds w a = match e : M.act w.state with
    | .done _ => .leaf
    | .round _ _ => .node fun g => M.rounds _ (a.inv (.step e g)) := by
  cases a
  rfl

theorem solved (w : M.World) (a : Acc M.Child w) {goal}
    (ok : ∀ F, Agrees w.known w.data F → M.Returns F w.state (goal F)) :
    Solves goal w.known w.data (M.rounds w a) := by
  induction a with
  | intro w acc ih =>
    rw [unfoldRounds]
    split
    next v e =>
      apply Solves.done v
      intro F h
      have r := ok F h
      generalize w.state = x at r e
      cases r with
      | done d => rw [d] at e; exact Action.done.inj e
      | round d _ => rw [d] at e; contradiction
    next B next e =>
      apply Solves.round B
      · intro g h same
        have eq := M.advanceEq w B next g h same
        exact congrArg (fun z : {u // Acc M.Child u} => M.rounds z.val z.property)
          (Subtype.ext (a1 := ⟨_,acc _ (.step e g)⟩) (a2 := ⟨_,acc _ (.step e h)⟩) eq)
      intro g
      apply Solves.congr _ (M.stored w B g)
      apply ih _ (.step e g)
      intro F known
      have old : Agrees w.known w.data F := by
        intro i hi
        obtain ⟨mem,eq⟩ := M.grow (.step e g) hi
        exact eq.symm.trans (known i mem)
      rw [M.follows (.step e g) known e]
      have r := ok F old
      generalize w.state = x at r e
      cases r with
      | done d => rw [d] at e; contradiction
      | round d rest => rw [d] at e; cases e; exact rest

theorem adversary {C : Codec} {out : Output} (sep : Separates C out) (t : Tree Nat)
    (h : M.Correct (path C out t 0 0)) : t ≼ M.rounds M.init (M.accessible h) :=
  (exactPath sep t).2 _ (M.solved M.init (M.accessible h) (goal := path C out t 0 0) fun F _ => h F)
#print axioms adversary

open Addressed

def evaluator (q : Query) : Strategy where
  S := Query
  start := q
  act
    | .answer v => .done v
    | .read a k => .round [a] (fun rs => k (rs.headD 0))

theorem evaluatorCorrect (q : Query) : (evaluator q).Correct (task q) := by
  intro F
  suffices ∀ t, (evaluator q).Returns F t (task t F) from this q
  intro t
  induction t with
  | answer => exact .done rfl
  | read a k ih =>
    exact .round (B := [a]) (next := fun rs => k (rs.headD 0)) rfl (ih (F a))

theorem evaluatorBound (q : Query) :
    (evaluator q).rounds (evaluator q).init ((evaluator q).accessible (evaluatorCorrect q)) ≼
      project q := by
  suffices ∀ (t : Query) (w : (evaluator q).World) (acc : Acc (evaluator q).Child w),
      w.state = t → (evaluator q).rounds w acc ≼ project t from this q _ _ rfl
  intro t
  induction t with
  | answer v =>
    rintro ⟨x,P,f⟩ acc eq
    change x = Query.answer v at eq
    subst x
    rw [unfoldRounds]
    trivial
  | read a k ih =>
    rintro ⟨x,P,f⟩ acc eq
    change x = Query.read a k at eq
    subst x
    rw [unfoldRounds]
    intro g
    exact ⟨extend P f g a, ih _ _ _ rfl⟩

def Exact (goal : Task) (t : Tree Nat) :=
  (∃ (A : Strategy) (h : A.Correct goal), A.rounds A.init (A.accessible h) ≼ t) ∧
  ∀ (A : Strategy) (h : A.Correct goal), t ≼ A.rounds A.init (A.accessible h)

theorem exactService {C : Codec} {out : Output} (sep : Separates C out) (t : Tree Nat) :
    Exact (path C out t 0 0) t := by
  refine ⟨?_,fun A => A.adversary sep t⟩
  rw [← implements]
  exact ⟨_,evaluatorCorrect _,Tree.trans (evaluatorBound _) (projectService _ _ _ _ _).1⟩

#print axioms exactService
end Strategy
end Aperture.Batch
