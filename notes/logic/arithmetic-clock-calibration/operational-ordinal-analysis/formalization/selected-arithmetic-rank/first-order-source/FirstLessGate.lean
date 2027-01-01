import FirstArithmeticGate

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace ArithmeticCalculusL2
open Scoped Named Z3Source
variable {n r:Nat}{G:List (F n r)}{a b:F n r}
attribute [local simp] Checked.castProofRight Checked.castProofLeft firstEqSubstN firstPa2 firstPa4 firstPa6 firstInductionN
@[simp] theorem firstLessFlat (x y:N n): (less (r:=r) x y).flat:=rfl
@[simp] theorem firstLessIntro {a b:N n}(w:N n)(p:Typed G (.eq (.add a (.succ w)) b)):
 FirstTyped (lessIntro w p)↔FirstTyped p:=by
 simp [lessIntro,less,FirstTyped,F.flat,F.raw,arith,Fm.eqN,F.sub,F.run,N.run,N.drop]
theorem firstLessZero (a:N n):FirstTyped (lessZero (r:=r) a):=by
 simp [lessZero,FirstTyped,F.flat,F.raw,arith,Fm.eqN,less,F.sub,F.run,N.run,N.drop]
theorem firstCompareStepProof (a b w:N n):FirstTyped (compareStepProof (r:=r) a b w):=by
 simp [compareStepProof,FirstTyped,F.flat,F.raw,arith,Fm.eqN,less,F.sub,F.run,N.run,N.drop]
theorem firstCompareStep (a b w:N n)(p:Typed G (.eq (.add a w) b)):
 FirstTyped (compareStep a b w p)↔FirstTyped p:=by
 simp [compareStep,firstCompareStepProof]
theorem firstLessSuccForward (a b:N n):FirstTyped (lessSuccForward (r:=r) a b):=by
 simp [lessSuccForward,firstCompareStep,FirstTyped,F.flat,F.raw,arith,Fm.eqN,less,F.sub,F.run,N.run,N.drop]
theorem firstLessSuccBackward (a b:N n):FirstTyped (lessSuccBackward (r:=r) a b):=by
 simp [lessSuccBackward,FirstTyped,F.flat,F.raw,arith,Fm.eqN,less,F.sub,F.run,N.run,N.drop]
theorem firstNegativeOr (p:Typed G (.or a b))(ha:a.flat)(hb:b.flat):
 FirstTyped (negativeOr p)↔FirstTyped p:=by simp [negativeOr,ha,hb]
theorem firstNegativeOrBack (p:Typed G (.imp (.neg a) b))(ha:a.flat)(hb:b.flat):
 FirstTyped (negativeOrBack p)↔FirstTyped p:=by simp [negativeOrBack,ha,hb]
theorem firstAndNegative (p:Typed G (.and a b))(ha:a.flat)(hb:b.flat):
 FirstTyped (andNegative p)↔FirstTyped p:=by simp [andNegative,ha,hb]
theorem firstLessSucc (a b:N n):FirstTyped (lessSucc (r:=r) a b):=by
 simp [lessSucc,firstAndNegative,firstLessSuccForward,firstLessSuccBackward,firstNegativeOr,firstNegativeOrBack]
#print axioms firstLessZero
#print axioms firstLessSucc
end ArithmeticCalculusL2
