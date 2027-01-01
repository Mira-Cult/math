import FirstHilbertAxioms

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace ArithmeticCalculusL2
open Scoped Z3Source
variable {n r:Nat}{G:List (F n r)}{a b:F n r}{x y z:N n}
attribute [local simp] Checked.castProofRight Checked.castProofLeft firstEqSubstN firstPa2 firstPa4 firstPa6 firstInductionN
@[simp] theorem firstEqSymm (p:Typed G (.eq x y)):FirstTyped (eqSymm p)↔FirstTyped p:=by
 simp [eqSymm,FirstTyped,F.flat,F.raw,arith,Fm.eqN,F.sub,F.run,N.run,N.drop]
@[simp] theorem firstEqTrans (p:Typed G (.eq x y))(q:Typed G (.eq y z)):
 FirstTyped (eqTrans p q)↔FirstTyped p∧FirstTyped q:=by
 simp [eqTrans,FirstTyped,F.flat,F.raw,arith,Fm.eqN,F.sub,F.run,N.run,N.drop,and_comm,and_assoc]
@[simp] theorem firstSuccCong (p:Typed G (.eq x y)):FirstTyped (succCong p)↔FirstTyped p:=by
 simp [succCong,FirstTyped,F.flat,F.raw,arith,Fm.eqN,F.sub,F.run,N.run,N.drop]
@[simp] theorem firstAddCongRight (t:N n)(p:Typed G (.eq x y)):
 FirstTyped (addCongRight t p)↔FirstTyped p:=by
 simp [addCongRight,FirstTyped,F.flat,F.raw,arith,Fm.eqN,F.sub,F.run,N.run,N.drop]
@[simp] theorem firstIndUse (a:F (n+1) r)(h:a.flat)(base:Typed G (a.sub .zero))(step:Typed G (.allN (.imp a (nextBody a)))):
 FirstTyped (indUse a h base step)↔FirstTyped base∧FirstTyped step:=by
 have hf:(nextBody a).flat:=(F.flatRun a _ _).mpr h
 simp [indUse,h,hf]
@[simp] theorem firstEveryPred : FirstTyped (everyPred n r):=by
 simp [everyPred,hasPred,FirstTyped,F.flat,F.raw,arith,Fm.eqN]
@[simp] theorem firstPredCases (t:N n):FirstTyped (predCases (r:=r) (G:=G) t):=by
 simp [predCases,hasPred,FirstTyped,F.flat,F.raw,arith,Fm.eqN]
#print axioms firstEqTrans
#print axioms firstEveryPred
end ArithmeticCalculusL2
