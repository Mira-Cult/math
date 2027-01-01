import OrdinalAnalysisAdaptersPAClockReflection436.LogicalPrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Identity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR
/-- Exact three-positive-implication prefix of the original K2 sequent;
then a finite decision tree of three negative-implication rules reaches
identity. Each branch retains the whole side sequent. -/
def k2PrefixCore (p q r w i j l:PR k):PR k:=
  let A:=imp p (imp q r)
  let B:=imp p q
  let C:=imp p r
  let root:=imp A (imp B C)
  let w0:=two disjExtendPR root w
  let w1:=two disjExtendPR (imp B C) w0
  let w2:=two disjExtendPR C w1
  let w3:=three conjExtendPR A w2 i
  let w4:=three conjExtendPR (imp q r) w3 j
  let w5:=three conjExtendPR B w4 l
  chooseZero i (node .zero p w3 .zero)
    (chooseZero j (chooseZero l (node .zero p w5 .zero) (node .zero q w5 .zero)) (node .zero r w4 .zero))

/-- Every branch of the actual cut-free K2 prefix reaches a valid
identity state. Inputs are arbitrary PRA model formula codes and
numerical choices, including nonstandard values. -/
theorem k2PrefixCoreValid (p q r w i j l:PR k)(v:Fin k→M)
    (hp:at1 formHeightPR (eval p v)≠Z)(hq:at1 formHeightPR (eval q v)≠Z)(hr:at1 formHeightPR (eval r v)≠Z):
    identityAdmitted (eval (k2PrefixCore p q r w i j l) v):=by
  unfold k2PrefixCore
  simp only [chooseE,nodeExact,oneE,twoE,threeEActual,Equations.zero,imp,binModel,taggedModel,pairE,constE]
  change identityAdmitted (cond (eval i v) _ (cond (eval j v) (cond (eval l v) _ _) _))
  let P:=eval p v;let Q:=eval q v;let R:=eval r v
  let A:=impN P (impN Q R);let B:=impN P Q;let C:=impN P R
  let w0:=disjExtend (impN A (impN B C)) (eval w v)
  let w1:=disjExtend (impN B C) w0
  let w2:=disjExtend C w1
  let w3:=conjExtend A w2 (eval i v)
  let w4:=conjExtend (impN Q R) w3 (eval j v)
  let w5:=conjExtend B w4 (eval l v)
  change identityAdmitted (cond (eval i v) (nodeM Z P w3 Z)
    (cond (eval j v) (cond (eval l v) (nodeM Z P w5 Z) (nodeM Z Q w5 Z)) (nodeM Z R w4 Z)))
  by_cases hi:eval i v=Z
  · rw [hi,condZ]
    apply prefixIdentityValid _ _ hp
    · unfold w3 A;rw [conjExtendImp,ite_eq_left hi];exact memberHead _ _
    · unfold w3 A;rw [conjExtendImp,ite_eq_left hi];unfold w2 C;rw [disjExtendImp]
      exact memberTail _ _ _ (memberHead _ _)
  · rw [condNZ hi]
    by_cases hj:eval j v=Z
    · rw [hj,condZ]
      by_cases hl:eval l v=Z
      · rw [hl,condZ];apply prefixIdentityValid _ _ hp
        · unfold w5 B;rw [conjExtendImp,ite_eq_left hl];exact memberHead _ _
        · unfold w5 B;rw [conjExtendImp,ite_eq_left hl];unfold w4;rw [conjExtendImp,ite_eq_left hj];unfold w3 A;rw [conjExtendImp,ite_eq_right hi];unfold w2 C;rw [disjExtendImp]
          exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _)))
      · rw [condNZ hl];apply prefixIdentityValid _ _ hq
        · unfold w5 B;rw [conjExtendImp,ite_eq_right hl];unfold w4;rw [conjExtendImp,ite_eq_left hj];exact memberTail _ _ _ (memberHead _ _)
        · unfold w5 B;rw [conjExtendImp,ite_eq_right hl];exact memberHead _ _
    · rw [condNZ hj];apply prefixIdentityValid _ _ hr
      · unfold w4;rw [conjExtendImp,ite_eq_right hj];unfold w3 A;rw [conjExtendImp,ite_eq_right hi];unfold w2 C;rw [disjExtendImp]
        exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _)))
      · unfold w4;rw [conjExtendImp,ite_eq_right hj];exact memberHead _ _

/-- Actual K3 prefix: two disjunctions, one conjunction branch and
one negation flip, followed by the appropriate identity. -/
def k3PrefixCore (p q w i:PR k):PR k:=
  let A:=imp (neg q) (neg p)
  let B:=imp p q
  let w0:=two disjExtendPR (imp A B) w
  let w1:=two disjExtendPR B w0
  let w2:=three conjExtendPR A w1 i
  chooseZero i (node .zero q (two negExtendPR (positivePR (neg q)) w2) .zero)
    (node .zero p (two negExtendPR (negativePR (neg p)) w2) .zero)

theorem k3PrefixCoreValid (p q w i:PR k)(v:Fin k→M)
    (hp:at1 formHeightPR (eval p v)≠Z)(hq:at1 formHeightPR (eval q v)≠Z):
    identityAdmitted (eval (k3PrefixCore p q w i) v):=by
  unfold k3PrefixCore
  simp only [chooseE,nodeExact,oneE,twoE,threeEActual,Equations.zero,imp,PALogic.Spec.PA.Certificate.NumericalCheck.neg,binModel,taggedModel,pairE,constE,positivePR,negativePR]
  let P:=eval p v;let Q:=eval q v
  let A:=impN (negN Q) (negN P);let B:=impN P Q
  let w0:=disjExtend (impN A B) (eval w v)
  let w1:=disjExtend B w0
  let w2:=conjExtend A w1 (eval i v)
  change identityAdmitted (cond (eval i v) (nodeM Z Q (negExtend (Signed.rawPos (negN Q)) w2) Z)
    (nodeM Z P (negExtend (Signed.rawNeg (negN P)) w2) Z))
  by_cases hi:eval i v=Z
  · rw [hi,condZ,negExtendPos];apply prefixIdentityValid _ _ hq
    · unfold w2 A;rw [conjExtendImp,ite_eq_left hi];unfold w1 B;rw [disjExtendImp]
      exact memberTail _ _ _ (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _)))
    · exact memberHead _ _
  · rw [condNZ hi,negExtendNeg];apply prefixIdentityValid _ _ hp
    · exact memberHead _ _
    · unfold w2 A;rw [conjExtendImp,ite_eq_right hi];unfold w1 B;rw [disjExtendImp]
      exact memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))
#print axioms k2PrefixCoreValid
#print axioms k3PrefixCoreValid
end PALogic.Spec.PA.Signed.Identity
