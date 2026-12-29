import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR
import ArithmeticCoding.TaggedVector
import SourceProofTransport.Lazy.StockLazyUnifiedAdminDebtCore
import SourceProofTransport.Indexed.StockIndexedUnifiedReads

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRScaffold
open Aperture.Bridge Aperture.Code Aperture.Batch
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockLazyUnifiedCell (Env)
open StockLazyUnifiedAdminDebt (env cell exactRead)

def slots {F D : Frame} : ThinMap F D → List Nat
  | .nil => []
  | .cons p q => p.slot :: slots q

theorem pullProfile {Code : Frame → Type} {k : Nat} {C F D : Frame}
    (g : Env Code k C F) (lens : ThinMap F D) :
    env (g.pull lens) = (slots lens).map (fun i => (env g)[i]?.getD 0) := by
  induction lens with
  | nil => rfl
  | cons p q ih =>
    change cell (g.read p) :: env (g.pull q) = (env g)[p.slot]?.getD 0 ::
      (slots q).map (fun i => (env g)[i]?.getD 0)
    rw [ih,exactRead]

theorem profileLength {Code : Frame → Type} {k : Nat} {C F : Frame}
    (g : Env Code k C F) : (env g).length = F.length := by
  cases g with
  | nil => rfl
  | cons p tl => simp [env,profileLength tl]
termination_by structural g

theorem lookupActual {Code : Frame → Type} {k : Nat} {C F : Frame}
    (g : Env Code k C F) {r : Role} {m : Signed} (h : Read F r m) :
    test lookupPR h.slot (vec (env g)) = cell (g.read h) + 1 := by
  rw [lookupVec,← exactRead g h]
  have inRange : h.slot < (env g).length := by
    rw [profileLength]
    exact (List.getElem?_eq_some_iff.mp h.hit).1
  rw [List.getElem?_eq_getElem inRange]
  rfl

theorem underProfile {Code : Frame → Type} {k : Nat} {C F : Frame}
    (g : Env Code k C F) (scope : Frame) :
    env (StockIndexedUnifiedReads.envUnder g scope) = env g := by
  induction scope with
  | nil => rfl
  | cons row rest ih =>
    change env ((StockIndexedUnifiedReads.envUnder g rest).lift row) = _
    rw [StockLazyUnifiedAdminDebt.envLift,ih]

theorem lookupScoped {Code : Frame → Type} {k : Nat} {C F D : Frame}
    (g : Env Code k C F) (lens : ThinMap F D) (scope : Frame)
    {r : Role} {m : Signed} (h : Read D r m) :
    test lookupPR h.slot (vec (env ((StockIndexedUnifiedReads.envUnder g scope).pull lens))) =
      test lookupPR (StockIndexedCutTree.AndGate.readParent lens h).slot (vec (env g)) := by
  rw [lookupActual,lookupActual,StockIndexedUnifiedReads.readUnderPull]
  have inert : ∀ (b : Frame), cell (StockIndexedUnifiedReads.cellUnder
      (g.read (StockIndexedCutTree.AndGate.readParent lens h)) b) =
        cell (g.read (StockIndexedCutTree.AndGate.readParent lens h)) := by
    intro b
    induction b with
    | nil => rfl
    | cons row rest ih =>
      change cell ((StockIndexedUnifiedReads.cellUnder _ rest).lift row) = _
      rw [StockLazyUnifiedAdminDebt.cellLift,ih]
  rw [inert scope]

def pullStep : PR 5 :=
  inc (pair (valuePR (valuePR (sub (.proj 2) (inc (.proj 1))) (.proj 3)) (.proj 4)) (.proj 0))

def pullPR : PR 4 := .recN .zero pullStep

def run4 (p : PR 4) (fuel width order values : Nat) : Nat :=
  p.eval (cons fuel (cons width (cons order (cons values Fin.elim0))))

private theorem pullStepExact (acc i width : Nat) (order values : List Nat) :
    pullStep.eval (cons acc (cons i (cons width (cons (vec order) (cons (vec values) Fin.elim0))))) =
      encode ((values[(order[width-(i+1)]?).getD 0]?).getD 0) acc + 1 := by
  unfold pullStep
  rw [runInc,runPair,valueExact _ _ _ values rfl,valueExact _ _ _ order rfl,runSub,runInc]
  rfl

theorem pullSuffixExact (order profile : List Nat) (i : Nat) (room : i ≤ order.length) :
    run4 pullPR i order.length (vec order) (vec profile) =
      vec ((order.drop (order.length-i)).map (fun j => (profile[j]?).getD 0)) := by
  induction i with
  | zero =>
    change 0 = _
    simp [List.drop_eq_nil_of_le (Nat.le_refl order.length),vec]
  | succ i ih =>
    let j := order.length-(i+1)
    have within : j < order.length := by omega
    have rest : j+1 = order.length-i := by omega
    let orderCode := vec order
    let profileCode := vec profile
    change pullStep.eval (cons (run4 pullPR i order.length orderCode profileCode)
        (cons i (cons order.length (cons orderCode (cons profileCode Fin.elim0))))) = _
    rw [pullStepExact,ih (by omega)]
    change encode ((profile[(order[j]?).getD 0]?).getD 0)
      (vec ((order.drop (order.length-i)).map (fun j => (profile[j]?).getD 0))) + 1 = _
    rw [List.getElem?_eq_getElem within]
    change _ = vec ((order.drop j).map (fun j => (profile[j]?).getD 0))
    rw [List.drop_eq_getElem_cons within, List.map_cons,rest]
    rfl

theorem pullActual {Code : Frame → Type} {k : Nat} {C F D : Frame}
    (g : Env Code k C F) (lens : ThinMap F D) (scope : Frame) :
    let order := slots lens
    run4 pullPR order.length order.length (vec order) (vec (env g)) =
      vec (env ((StockIndexedUnifiedReads.envUnder g scope).pull lens)) := by
  dsimp only
  rw [pullSuffixExact _ _ _ (Nat.le_refl _),Nat.sub_self,List.drop_zero,pullProfile,underProfile]

/- Finite coding of a constructor with an already-coded argument list.
The tag distinction is retained; this is not a type-validating decoder. -/
/-- A supplied coded one-step function can be iterated PR. Providers are
a named parameter, not inferred primitive recursive from Lean totality. -/
def iteratePR (step : PR 1) : PR 2 := .recN (.proj 0) (one step (.proj 0))

def walk (step : Nat → Nat) (seed : Nat) : Nat → Nat
  | 0 => seed
  | n+1 => step (walk step seed n)

theorem runIteratePR (step : PR 1) (n seed : Nat) :
    test (iteratePR step) n seed = walk (unary step) seed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (one step (.proj 0) : PR 3).eval
      (cons (test (iteratePR step) n seed) (cons n (cons seed Fin.elim0))) = _
    rw [runOne]
    change unary step (test (iteratePR step) n seed) = _
    rw [ih]
    rfl

def adminStep (active step : PR 1) : PR 1 :=
  chooseZero (one active (.proj 0)) (.proj 0) (one step (.proj 0))

theorem adminStepExact (active step : PR 1) (s : Nat) :
    unary (adminStep active step) s = if unary active s = 0 then s else unary step s := by
  unfold unary adminStep
  rw [runChoose,runOne,runOne]
  rfl

def adminBlock (active step : PR 1) : PR 2 := iteratePR (adminStep active step)

theorem adminBlockExact (active step : PR 1) (bound s : Nat) :
    test (adminBlock active step) bound s =
      walk (fun t => if unary active t = 0 then t else unary step t) s bound := by
  unfold adminBlock
  rw [runIteratePR]
  congr 1
  funext t
  exact adminStepExact active step t

theorem walkAfterFirst (f : Nat → Nat) (x n : Nat) :
    walk f (f x) n = walk f x (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih

theorem walkFixed (f : Nat → Nat) (x n : Nat) (h : f x = x) :
    walk f x n = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [walk,ih,h]

/-- Clock-free administrative segmentation reduced to primitive
recursion with a finite exact charge. The coded actionPR interpreter is
an explicit input; this does not bound provider material recursion. -/
theorem blockStopsAtBoundary (active actionPR : PR 1) (debt : Nat → Nat)
    (strict : ∀ x, unary active x ≠ 0 → debt (unary actionPR x) < debt x)
    (fuel s : Nat) (enough : debt s ≤ fuel) :
    unary active (test (adminBlock active actionPR) fuel s) = 0 := by
  rw [adminBlockExact]
  let f := fun x : Nat => if unary active x = 0 then x else unary actionPR x
  change unary active (walk f s fuel) = 0
  induction fuel generalizing s with
  | zero =>
    change unary active s = 0
    by_cases openAt : unary active s = 0
    · exact openAt
    · have less := strict s openAt
      omega
  | succ n ih =>
    by_cases h : unary active s = 0
    · rw [walkFixed f s (n+1) (by simp [f,h])]
      exact h
    · rw [← walkAfterFirst f s n]
      have run : f s = unary actionPR s := by simp [f,h]
      have less := strict s h
      apply ih
      rw [run]
      omega

#print axioms blockStopsAtBoundary
#print axioms pullActual
#print axioms lookupActual
#print axioms lookupScoped
#print axioms nodeExact
#print axioms adminBlockExact
end StockIndexedUnifiedPRScaffold
