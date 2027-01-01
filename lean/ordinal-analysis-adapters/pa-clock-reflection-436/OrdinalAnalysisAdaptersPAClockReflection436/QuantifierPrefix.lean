import OrdinalAnalysisAdaptersPAClockReflection436.LogicalPrefix
import OrdinalAnalysisAdaptersPAModel436.PAModelSubAbsent
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR
/-- A quantifier branch is a genuine numerical instantiation of its
literal signed raw principal and retains the entire side sequent. -/
def quantExtendPR :PR 3:=prepend (lhsView (two principalPR (.proj 0) (.proj 2))) (.proj 1)
def quantExtend (s w i:M):M:=at3 quantExtendPR s w i

theorem quantExtendPos (x a w i:M):quantExtend (Signed.rawPos (allN x a)) w i=consN (Signed.rawPos (instRaw x a i)) w:=by
  unfold quantExtend quantExtendPR at3 prepend
  simp only [incE,pairE,lhsView,oneE,twoE,Equations.proj,fE,gE,Equations.zero]
  change consN (F (G (principalM (Signed.rawPos (allN x a)) i))) w=_
  rw [principalAllPos,Signed.pv,sndPair,fstPair]
theorem quantExtendNeg (x a w i:M):quantExtend (Signed.rawNeg (allN x a)) w i=consN (Signed.rawNeg (instRaw x a i)) w:=by
  unfold quantExtend quantExtendPR at3 prepend
  simp only [incE,pairE,lhsView,oneE,twoE,Equations.proj,fE,gE,Equations.zero]
  change consN (F (G (principalM (Signed.rawNeg (allN x a)) i))) w=_
  rw [principalAllNeg,Signed.pv,sndPair,fstPair]

def instNumeralRawCode (x a i:PR k):PR k:=two formSubPR a (Aperture.Code.pair x (one numeralRaw i))
theorem instNumeralRawRead (x a i:PR k)(v:Fin k→M):eval (instNumeralRawCode x a i) v=instRaw (eval x v) (eval a v) (eval i v):=by
  unfold instNumeralRawCode instRaw;rw [twoE,pairE,oneE]
theorem instRawImp (x p q i:M):instRaw x (impN p q) i=impN (instRaw x p i) (instRaw x q i):=by unfold instRaw impN;rw [subImp]

/-- Universal distributivity axiom: one universal reply n is reused
in both negative universals. The remaining conjunction picks its
corresponding genuine identity branch. -/
def allDistPrefixCore (x p q w i j:PR k):PR k:=
  let A:=all x (imp p q)
  let B:=all x p
  let C:=all x q
  let w0:=two disjExtendPR (imp A (imp B C)) w
  let w1:=two disjExtendPR (imp B C) w0
  let w2:=three quantExtendPR (positivePR C) w1 i
  let w3:=three quantExtendPR (negativePR B) w2 i
  let w4:=three quantExtendPR (negativePR A) w3 i
  let pi:=instNumeralRawCode x p i
  let qi:=instNumeralRawCode x q i
  let w5:=three conjExtendPR (imp pi qi) w4 j
  chooseZero j (node .zero pi w5 .zero) (node .zero qi w5 .zero)

theorem allDistPrefixCoreValid (x p q w i j:PR k)(v:Fin k→M)
    (hp:at1 formHeightPR (eval p v)≠Z)(hq:at1 formHeightPR (eval q v)≠Z):identityAdmitted (eval (allDistPrefixCore x p q w i j) v):=by
  unfold allDistPrefixCore
  simp only [chooseE,nodeExact,oneE,twoE,threeEActual,Equations.zero,imp,all,binModel,taggedModel,pairE,constE,positivePR,negativePR,instNumeralRawRead]
  let X:=eval x v;let P:=eval p v;let Q:=eval q v;let n:=eval i v
  let A:=allN X (impN P Q);let B:=allN X P;let C:=allN X Q
  let w0:=disjExtend (impN A (impN B C)) (eval w v)
  let w1:=disjExtend (impN B C) w0
  let w2:=quantExtend (Signed.rawPos C) w1 n
  let w3:=quantExtend (Signed.rawNeg B) w2 n
  let w4:=quantExtend (Signed.rawNeg A) w3 n
  let pi:=instRaw X P n;let qi:=instRaw X Q n
  let w5:=conjExtend (impN pi qi) w4 (eval j v)
  change identityAdmitted (cond (eval j v) (nodeM Z pi w5 Z) (nodeM Z qi w5 Z))
  by_cases hj:eval j v=Z
  · rw [hj,condZ];apply prefixIdentityValid _ _ (principalAllBranchValid _ _ _ hp)
    · unfold w5;rw [conjExtendImp,ite_eq_left hj];exact memberHead _ _
    · unfold w5;rw [conjExtendImp,ite_eq_left hj];unfold w4 A;rw [quantExtendNeg];unfold w3 B;rw [quantExtendNeg]
      exact memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))
  · rw [condNZ hj];apply prefixIdentityValid _ _ (principalAllBranchValid _ _ _ hq)
    · unfold w5;rw [conjExtendImp,ite_eq_right hj];unfold w4 A;rw [quantExtendNeg];unfold w3 B;rw [quantExtendNeg];unfold w2 C;rw [quantExtendPos]
      exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _)))
    · unfold w5;rw [conjExtendImp,ite_eq_right hj];exact memberHead _ _

/-- Vacuous universal axiom: a single numerical branch leaves the
original source formula exactly unchanged by the existing free-variable
substitution theorem. -/
def allVacuousPrefixCore (x p w i:PR k):PR k:=
  let C:=all x p
  let w0:=two disjExtendPR (imp p C) w
  let w1:=three quantExtendPR (positivePR C) w0 i
  node .zero p w1 .zero

theorem allVacuousPrefixCoreValid (x p w i:PR k)(v:Fin k→M)
    (hp:at1 formHeightPR (eval p v)≠Z)(hf:at2 freePR (eval p v) (eval x v)=Z):identityAdmitted (eval (allVacuousPrefixCore x p w i) v):=by
  unfold allVacuousPrefixCore
  simp only [nodeExact,twoE,threeEActual,Equations.zero,imp,all,binModel,taggedModel,pairE,constE,positivePR]
  change identityAdmitted (nodeM Z (eval p v) (quantExtend (Signed.rawPos (allN (eval x v) (eval p v)))
    (disjExtend (impN (eval p v) (allN (eval x v) (eval p v))) (eval w v)) (eval i v)) Z)
  rw [quantExtendPos,disjExtendImp]
  have e:instRaw (eval x v) (eval p v) (eval i v)=eval p v:=formSubAbsent _ _ _ hp hf
  rw [e]
  apply prefixIdentityValid _ _ hp
  · exact memberHead _ _
  · exact memberTail _ _ _ (memberHead _ _)
#print axioms allDistPrefixCoreValid
#print axioms allVacuousPrefixCoreValid
end PALogic.Spec.PA.Signed.Identity
