import ArithmeticCalculusL2

/-! The arithmetic-only subcalculus of the exact Stock proof syntax.
This is the archived first-order gate with the finite induction-recipe
ceiling forgotten (that ceiling is supplied separately). -/
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace ArithmeticCalculusL2
open Z3Source Scoped
def FirstOnly : Pf→Prop
  | .cut a p q => arith a=true ∧ FirstOnly p ∧ FirstOnly q
  | .impL p q | .andR p q | .orL p q => FirstOnly p ∧ FirstOnly q
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p |
    .negL p | .negR p | .impR p | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p |
    .allL .nat _ _ p | .exR .nat _ _ p | .allR .nat _ _ p | .exL .nat _ _ p => FirstOnly p
  | .ind a | .eqSubst .nat _ _ a => arith a=true
  | .eqRefl .nat _ | .id _ | .botL | .pa _ => True
  | _ => False

namespace Checked
variable {c:Ctx}{G D H:List Fm}{a b:Fm}
theorem castProofLeft {G':List Fm}(h:G=G')(e:Checked c G D=Checked c G' D)
    (p:Checked c G D):(cast e p).proof=p.proof:=by subst G'; rfl
theorem castProofRight {D':List Fm}(h:D=D')(e:Checked c G D=Checked c G D')
    (p:Checked c G D):(cast e p).proof=p.proof:=by subst D'; rfl
@[simp] theorem firstHyp (a:Fm)(h:a.wf c=true):FirstOnly (hyp c a h).proof:=trivial
@[simp] theorem firstBot :FirstOnly (bot c).proof:=trivial
@[simp] theorem firstWkL (p:Checked c G D)(a:Fm)(h:a.wf c=true):
 FirstOnly (wkL a h p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstWkR (p:Checked c G D)(a:Fm)(h:a.wf c=true):
 FirstOnly (wkR a h p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstMoveL (p:Checked c (a::G) D)(k:Nat)(h:insertAt? k a G=some H):
 FirstOnly (moveL k h p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstMoveR (p:Checked c G (a::D))(k:Nat)(h:insertAt? k a D=some H):
 FirstOnly (moveR k h p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstAppendL (p:Checked c G D)(a:Fm)(h:a.wf c=true):
 FirstOnly (appendL p a h).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstAppendR (p:Checked c G D)(a:Fm)(h:a.wf c=true):
 FirstOnly (appendR p a h).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstAppendManyL (p:Checked c G D)(H:List Fm)(h:∀ a∈H,a.wf c=true):
 FirstOnly (appendManyL p H h).proof↔FirstOnly p.proof:=by
  induction H generalizing G with
  | nil=>
    have e:G=G++[]:=by simp
    have eq:Checked c G D=Checked c (G++[]) D:=congrArg (fun l=>Checked c l D) e
    change FirstOnly (cast eq p).proof ↔ _
    rw [castProofLeft e]
  | cons a H ih=>
    have e:(G++[a])++H=G++a::H:=by simp [List.append_assoc]
    have eq:Checked c ((G++[a])++H) D=Checked c (G++a::H) D:=congrArg (fun l=>Checked c l D) e
    let q:=appendManyL (appendL p a (h a (.head _))) H (fun x hx=>h x (.tail _ hx))
    change FirstOnly (cast eq q).proof ↔ _
    rw [castProofLeft e]
    exact (ih _ _).trans (firstAppendL p a _)
@[simp] theorem firstSingletonHyp (G:List Fm)(ha:a∈G)(h:∀ x∈G,x.wf c=true):
 FirstOnly (singletonHyp G ha h).proof:=by
 induction G with
 | nil=>contradiction
 | cons b G ih=>
   by_cases e:a=b
   · subst b;simp [singletonHyp]
   · have t:=ih ((List.mem_cons.mp ha).resolve_left e) (fun x hx=>h x (.tail _ hx))
     simpa [singletonHyp,e] using t
@[simp] theorem firstCut (p:Checked c G (a::D))(q:Checked c (a::G) D)(h:a.wf c=true):
 FirstOnly (cut a h p q).proof↔arith a=true ∧ FirstOnly p.proof ∧ FirstOnly q.proof:=Iff.rfl
@[simp] theorem firstImpL (p:Checked c G (a::D))(q:Checked c (b::G) D):
 FirstOnly (impL p q).proof↔FirstOnly p.proof ∧ FirstOnly q.proof:=Iff.rfl
@[simp] theorem firstImpR (p:Checked c (a::G) (b::D)):
 FirstOnly (impR p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstNegL (p:Checked c G (a::D)):
 FirstOnly (negL p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstNegR (p:Checked c (a::G) D):
 FirstOnly (negR p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstAndL1 (p:Checked c (a::G) D)(h:b.wf c=true):
 FirstOnly (andL1 b h p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstAndL2 (p:Checked c (b::G) D)(h:a.wf c=true):
 FirstOnly (andL2 a h p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstAndR (p:Checked c G (a::D))(q:Checked c G (b::D)):
 FirstOnly (andR p q).proof↔FirstOnly p.proof∧FirstOnly q.proof:=Iff.rfl
@[simp] theorem firstOrL (p:Checked c (a::G) D)(q:Checked c (b::G) D):
 FirstOnly (orL p q).proof↔FirstOnly p.proof∧FirstOnly q.proof:=Iff.rfl
@[simp] theorem firstOrR1 (p:Checked c G (a::D))(h:b.wf c=true):
 FirstOnly (orR1 b h p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstOrR2 (p:Checked c G (b::D))(h:a.wf c=true):
 FirstOnly (orR2 a h p).proof↔FirstOnly p.proof:=Iff.rfl
@[simp] theorem firstMP (p:Checked c G [.imp a b])(q:Checked c G [a]):
 FirstOnly (mp p q).proof↔(arith a=true ∧ arith b=true) ∧ FirstOnly p.proof∧FirstOnly q.proof:=by
  simp [mp,arith,Bool.and_eq_true]
@[simp] theorem firstApplyCut (p:Checked c G [a])(q:Checked c (a::G) [b]):
 FirstOnly (applyCut p q).proof↔arith a=true ∧ FirstOnly p.proof∧FirstOnly q.proof:=by
  simp [applyCut]
@[simp] theorem firstContradiction (p:Checked c G [a])(q:Checked c G [.neg a]):
 FirstOnly (contradiction p q).proof↔arith a=true ∧ FirstOnly q.proof∧FirstOnly p.proof:=by
  simp [contradiction,arith]
@[simp] theorem firstClassical (p:Checked c (.neg a::G) [])(h:a.wf c=true):
 FirstOnly (classical p h).proof↔arith a=true ∧ FirstOnly p.proof:=by
  simp [classical,arith]
end Checked
#print axioms Checked.firstMP
end ArithmeticCalculusL2
