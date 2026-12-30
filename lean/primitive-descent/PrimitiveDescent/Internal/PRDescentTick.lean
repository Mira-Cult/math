import GradedClocks.Internal.ApertureGradedRaw
import FiniteOrderAnalysis.Internal.ApertureWideSlices

/-! Finite policy prefixes. No well-founded game, global safety,
    cofinality, or semantic realization is used by these comparisons. -/
namespace Aperture.Graded.PrimitiveDescent
open Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code (E unary one two runOne runTwo runChoose runInc chooseZero
  runIterate constEq varEq pairEq leftEq rightEq tlEq hdEq incEq zeroEq
  compareExact liveTest)
open Aperture.Graded.Code (applyTwo)

variable {g d : Nat}

/-- One deterministic tick; an unreachable stuck state stutters. -/
def tick (b : Raw.Body g d) : Raw.Config g d → Raw.Config g d
  | .run x (op::k) => step (Raw.rules b) x k 0 op
  | s => s

/-- The physical digit can differ from the fixed raw input 0. -/
def digit (b : Raw.Body g d) : Raw.Config g d → Nat
  | .run _ (op::_) => (Raw.control b op).getD 0
  | _ => 0

def after (b : Raw.Body g d) (s : Raw.Config g d) : Nat → Raw.Config g d
  | 0 => s
  | n+1 => after b (tick b s) n

def word (b : Raw.Body g d) (s : Raw.Config g d) : Nat → Word
  | 0 => []
  | n+1 => digit b s :: word b (tick b s) n

def active : Raw.Config g d → Prop
  | .run _ (_::_) => True
  | _ => False

/-- Only the first n ticks are required, not a globally infinite run. -/
def Ready (b : Raw.Body g d) (s : Raw.Config g d) (n : Nat) :=
  ∀ j, j < n → active (after b s j)

theorem appendDigit (b : Raw.Body g d) (s : Raw.Config g d) (n : Nat) :
    word b s (n+1) = word b s n ++ [digit b (after b s n)] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (digit b s)) (ih (tick b s))

theorem policyLegal (b : Raw.Body g d) (s : Raw.Config g d) (n : Nat)
    (h : Ready b s n) : Code.legal g d (Raw.project s) (word b s n) = true := by
  induction n generalizing s with
  | zero => simp [word,Code.legal]
  | succ n ih =>
    have a : active s := h 0 (Nat.zero_lt_succ _)
    have t : Ready b (tick b s) n := fun j hj => h (j+1) (Nat.succ_lt_succ hj)
    have u := ih _ t
    cases s with
    | blocked => exact False.elim a
    | run x k =>
      cases k with
      | nil => exact False.elim a
      | cons op k =>
        rw [tick,Raw.stepMap] at u
        rw [word,Raw.project,List.map_cons,Code.legal,digit]
        exact u

/-- Syntactic, list-recursive legality, as opposed to valid on a wf tree. -/
def Fits (g d : Nat) (w : Word) := Code.legal g d Graded.start w = true

structure Progress (g d : Nat) (v w : Word) : Prop where
  later : Fits g d v
  prior : Fits g d w
  less : before v w = true

theorem advances (b : Raw.Body g d) (n : Nat) (h : Ready b Graded.start (n+1)) :
    Progress g d (word b Graded.start (n+1)) (word b Graded.start n) := by
  refine ⟨policyLegal b Graded.start _ h,policyLegal b Graded.start n ?_,?_⟩
  · exact fun j hj => h j (Nat.lt_succ_of_lt hj)
  · rw [appendDigit]
    exact earlierExtension _ _

theorem sliceDown {v w : Word} (h : Progress g d v w) :
    test (Code.program g d) (pack v) (pack w) = 1 := by
  unfold test Code.program
  simp only [runChoose,runOne,Code.legalCodeExact]
  change (if (if Code.legal g d Graded.start (unpack (pack v)) then 1 else 0 : Nat) = 0
    then _ else if (if Code.legal g d Graded.start (unpack (pack w)) then 1 else 0 : Nat) = 0
      then 0 else test Aperture.Code.compareWords (pack v) (pack w)) = 1
  rw [compareExact,unpack_pack,unpack_pack,h.later,h.prior,h.less]
  rfl

/-- Re-establish the two headers using only bounded recognition.
    In particular we do not appeal to Wide.fixedSlice or Wide.fullSlice,
    which pass through validity of the well-founded history tree. -/
theorem headerAccept (g : Nat) (d t : E) (s : Nat) :
    unary (Wide.accept g d t) s =
      if Code.legal g (unary d s) Graded.start (unpack (unary t s))
      then 1 else 0 := by
  have h := Code.legalLoop (Wide.transition g (unary d s)) (unary t s) (unary t s)
    (Nat.le_refl _) Graded.start
  have ext (p x : E) : unary (one p x) s = unary p (unary x s) := runOne _ _ _
  rw [Wide.accept,ext,applyTwo,pairEq,incEq,pairEq,constEq,runIterate]
  exact h

theorem dynamicAccept (g d t : E) (s : Nat) :
    unary (Wide.Dynamic.accept g d t) s =
      if Code.legal (unary g s) (unary d s) Graded.start (unpack (unary t s))
      then 1 else 0 := by
  have h := Code.legalLoop (Wide.Dynamic.transition (unary g s) (unary d s))
    (unary t s) (unary t s) (Nat.le_refl _) Graded.start
  have ext (p x : E) : unary (one p x) s = unary p (unary x s) := runOne _ _ _
  rw [Wide.Dynamic.accept,ext,applyTwo,pairEq,incEq,pairEq,pairEq,constEq,runIterate]
  exact h

theorem headerLegal {w : Word} (h : Fits g d w) :
    unary (Wide.legalCode g) (Wide.row d (pack w)) = 1 := by
  simp only [Wide.legalCode,zeroEq,varEq,constEq,Wide.row,Nat.succ_ne_zero,ite_false,
    headerAccept,hdEq,tlEq,Nat.add_sub_cancel,decoded,unpack_pack]
  exact ite_eq_left h

theorem doubleLegal {w : Word} (h : Fits g d w) :
    unary Wide.literalValid (Wide.seat g d (pack w)) = 1 := by
  simp only [Wide.literalValid,Wide.Dynamic.legal,zeroEq,rightEq,leftEq,varEq,
    Wide.seat,decoded,Wide.row,Nat.succ_ne_zero,ite_false,dynamicAccept,hdEq,tlEq,
    Nat.add_sub_cancel,unpack_pack]
  exact ite_eq_left h

theorem headerDown {v w : Word} (h : Progress g d v w) :
    test (Wide.program g) (Wide.row d (pack v)) (Wide.row d (pack w)) = 1 := by
  have a := headerLegal h.later
  have b := headerLegal h.prior
  let i := Wide.row d (pack v)
  let j := Wide.row d (pack w)
  have e : test (Wide.program g) i j = test Aperture.Code.compareWords i j := by
    unfold test Wide.program
    simp only [runChoose,runOne]
    change (if unary (Wide.legalCode g) i = 0 then _
      else if unary (Wide.legalCode g) j = 0 then 0 else _) = _
    simp only [i,j,a,b,Nat.one_ne_zero,ite_false]
  rw [e,compareExact]
  simp [i,j,Wide.rowWord,unpack_pack,before,h.less]

theorem limitDown {v w : Word} (h : Progress g d v w) :
    test Wide.literal (Wide.seat g d (pack v)) (Wide.seat g d (pack w)) = 1 := by
  have a := doubleLegal h.later
  have b := doubleLegal h.prior
  let i := Wide.seat g d (pack v)
  let j := Wide.seat g d (pack w)
  have e : test Wide.literal i j = test Aperture.Code.compareWords (i+1) (j+1) := by
    unfold test Wide.literal
    simp only [runChoose,runOne,runTwo,runInc]
    change (if unary Wide.literalValid i = 0 then _
      else if unary Wide.literalValid j = 0 then 0 else _) = _
    simp only [i,j,a,b,Nat.one_ne_zero,ite_false]
    rfl
  rw [e,compareExact]
  have z (u : Word) : unpack (Wide.seat g d (pack u)+1) = g :: d :: u := by
    rw [Wide.seat,unpack,decoded,Wide.rowWord,unpack_pack]
  simp [i,j,z,before,h.less]

def stage (b : Raw.Body g d) (n : Nat) := pack (word b Graded.start n)
def staticStage (b : Raw.Body g d) (n : Nat) := Wide.seat g d (stage b n)

theorem finiteTick (b : Raw.Body g d) (n : Nat) (h : Ready b Graded.start (n+1)) :
    test (Code.program g d) (stage b (n+1)) (stage b n) = 1 ∧
    test (Wide.program g) (Wide.row d (stage b (n+1))) (Wide.row d (stage b n)) = 1 ∧
    test Wide.literal (staticStage b (n+1)) (staticStage b n) = 1 := by
  have z := advances b n h
  exact ⟨sliceDown z,headerDown z,limitDown z⟩

#print axioms policyLegal
#print axioms finiteTick
end Aperture.Graded.PrimitiveDescent
