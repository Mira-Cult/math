import FirstOrderOpen
import ArithmeticCalculusL2.Normalization
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace ArithmeticCalculusL2
open Scoped Named Z3Source
variable {n r:Nat}{G:List (F n r)}{a b c d:F n r}
attribute [local simp] Checked.castProofRight Checked.castProofLeft firstEqReflN
def FirstEqv {a b:F n r}(e:Equivalent a b):Prop:=FirstTyped e.1 ∧ FirstTyped e.2
theorem firstEqvId (a:F n r):FirstEqv (eqvId a):=by simp [FirstEqv,eqvId]
theorem firstEqvSym (e:Equivalent a b)(he:FirstEqv e):FirstEqv (eqvSym e):=⟨he.2,he.1⟩
theorem firstEqvTrans (e:Equivalent a b)(f:Equivalent b c)(ha:a.flat)(hb:b.flat)(hc:c.flat)(he:FirstEqv e)(hf:FirstEqv f):FirstEqv (eqvTrans e f):=by
 simp [FirstEqv,eqvTrans,ha,hb,hc,he.1,he.2,hf.1,hf.2]
theorem firstEqvApply (e:Equivalent a b)(p:Typed G a)(ha:a.flat)(hb:b.flat)(he:FirstEqv e)(hp:FirstTyped p):FirstTyped (eqvApply e p):=by
 simp [eqvApply,ha,hb,he.1,hp]
theorem firstEqvNeg (e:Equivalent a b)(ha:a.flat)(hb:b.flat)(he:FirstEqv e):FirstEqv (eqvNeg e):=by
 simp [FirstEqv,eqvNeg,ha,hb,he.1,he.2]
theorem firstEqvImp (e:Equivalent a b)(f:Equivalent c d)(ha:a.flat)(hb:b.flat)(hc:c.flat)(hd:d.flat)(he:FirstEqv e)(hf:FirstEqv f):FirstEqv (eqvImp e f):=by
 simp [FirstEqv,eqvImp,ha,hb,hc,hd,he.1,he.2,hf.1,hf.2,flatImp]
theorem firstEqvAnd (e:Equivalent a b)(f:Equivalent c d)(ha:a.flat)(hb:b.flat)(hc:c.flat)(hd:d.flat)(he:FirstEqv e)(hf:FirstEqv f):FirstEqv (eqvAnd e f):=by
 simp [FirstEqv,eqvAnd,eqvApply,eqvSym,ha,hb,hc,hd,he.1,he.2,hf.1,hf.2]
theorem firstEqvOr (e:Equivalent a b)(f:Equivalent c d)(ha:a.flat)(hb:b.flat)(hc:c.flat)(hd:d.flat)(he:FirstEqv e)(hf:FirstEqv f):FirstEqv (eqvOr e f):=by
 simp [FirstEqv,eqvOr,eqvApply,eqvSym,ha,hb,hc,hd,he.1,he.2,hf.1,hf.2]
theorem firstExOpenN {H:List (F (n+1) r)}{a:F (n+1) r}(p:Typed H a)(_ha:a.flat):
 FirstTyped (exOpenN p)↔FirstTyped p:=by
 unfold exOpenN
 rw [firstExIntroN]
 exact Iff.of_eq (congrArg FirstOnly (Checked.castProofRight (congrArg (fun q:F (n+1) r=>[q.raw]) (openSubN a).symm) _ p))
theorem firstEqvAllN {a b:F (n+1) r}(e:Equivalent a b)(ha:a.flat)(hb:b.flat)(he:FirstEqv e):FirstEqv (eqvAllN e):=by
 simp [FirstEqv,eqvAllN,eqvApply,eqvSym,firstAllOpenN,ha,hb,he.1,he.2]
theorem firstEqvExN {a b:F (n+1) r}(e:Equivalent a b)(ha:a.flat)(hb:b.flat)(he:FirstEqv e):FirstEqv (eqvExN e):=by
 simp [FirstEqv,eqvExN,eqvApply,eqvSym,firstExOpenN,ha,hb,he.1,he.2]
theorem firstNegativeAndBack (p:Typed G (.neg (.imp a (.neg b))))(ha:a.flat)(hb:b.flat):FirstTyped (negativeAndBack p)↔FirstTyped p:=by
 simp [negativeAndBack,flatImp,ha,hb]
theorem firstExNegN {a:F (n+1) r}(p:Typed G (.exN a))(ha:a.flat):FirstTyped (exNegN p)↔FirstTyped p:=by
 simp [exNegN,firstAllOpenN,ha]
theorem firstExNegBackN {a:F (n+1) r}(p:Typed G (.neg (.allN (.neg a))))(ha:a.flat):FirstTyped (exNegBackN p)↔FirstTyped p:=by
 simp [exNegBackN,firstExOpenN,ha]
end ArithmeticCalculusL2
