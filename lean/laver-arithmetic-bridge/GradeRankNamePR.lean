import GradeRankSelector
namespace NativeQuery.GradeRankSelector
open Aperture Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Descent
open Aperture.Code (E unary left right pair ltIf eqIf chooseZero constant pred one two compareWords)
def fixedDynamicCompare (g d y x : E) : E :=
  let a := Graded.Wide.Dynamic.accept g d y
  let b := Graded.Wide.Dynamic.accept g d x
  chooseZero a (chooseZero b (ltIf y x (constant 1) .zero) (constant 1))
    (chooseZero b .zero (two compareWords y x))

theorem fixedDynamicExact (g d y x : E) (s : Nat) :
    unary (fixedDynamicCompare g d y x) s =
      test (Graded.Code.program (unary g s) (unary d s)) (unary y s) (unary x s) := by
  simp only [fixedDynamicCompare,Aperture.Code.zeroEq,Graded.Wide.Dynamic.acceptSpec,
    Aperture.Code.ltEq,Aperture.Code.constEq,Aperture.Code.applyTwo]
  unfold test Graded.Code.program
  simp only [Aperture.Code.runChoose,Aperture.Code.runOne,Graded.Code.legalCodeExact,
    Aperture.Code.runLt,Aperture.Code.runInc]
  have e (w : Word) :
    Graded.Code.legal (unary g s) (unary d s) Graded.start w =
      valid (Graded.cap (unary g s) (unary d s) true) w :=
    Graded.Code.legalExact _ _ _ (Graded.accessible (Graded.clockStops _ _)) w
  rw [e,e]
  rfl

def nameCore (g : Nat) : E :=
  let y := left (.proj 0)
  let x := right (.proj 0)
  ltIf (left y) (left x) (constant 1)
    (eqIf (left y) (left x)
      (chooseZero (left x) (ltIf (right y) (right x) (constant 1) .zero)
        (fixedDynamicCompare (constant g) (one pred (left x)) (right y) (right x))) .zero)

def nameProgram (g : Nat) : PR 2 := one (nameCore g) (pair (.proj 0) (.proj 1))

theorem nameProgramExact (g y x : Nat) :
    test (nameProgram g) y x = if (nameOrder g).lt y x then 1 else 0 := by
  unfold test nameProgram
  rw [Aperture.Code.runOne,Aperture.Code.runPair]
  change unary (nameCore g) (encode y x) = _
  have oneE (f t : E) (s : Nat) : unary (one f t) s = unary f (unary t s) := Aperture.Code.runOne _ _ _
  have zeroE (s : Nat) : unary (.zero : E) s = 0 := rfl
  simp only [nameCore,Aperture.Code.ltEq,Aperture.Code.ifEq,Aperture.Code.constEq,
    Aperture.Code.zeroEq,fixedDynamicExact,oneE,zeroE,Aperture.Code.leftEq,
    Aperture.Code.rightEq,Aperture.Code.varEq,decoded,Aperture.Code.runPred]
  change (if (decode y).1 < (decode x).1 then 1 else if (decode y).1=(decode x).1
    then if (decode x).1=0 then (if (decode y).2<(decode x).2 then 1 else 0)
    else test (Graded.Code.program g ((decode x).1-1)) (decode y).2 (decode x).2 else 0) = _
  letI : Decidable (nameLt g y x) := (nameOrder g).test y x
  change _ = if nameLt g y x then 1 else 0
  by_cases h : (decode y).1<(decode x).1
  · simp [nameLt,h]
  · by_cases e : (decode y).1=(decode x).1
    · by_cases hz : (decode x).1=0
      · simp [nameLt,e,hz,block,natOrder]
      · obtain ⟨d,hd⟩ : ∃ d, (decode x).1=d+1 := ⟨(decode x).1-1,by omega⟩
        rw [Graded.Code.decides]
        simp [nameLt,e,hd,block]
    · simp [nameLt,h,e]


#print axioms nameProgramExact
end NativeQuery.GradeRankSelector
