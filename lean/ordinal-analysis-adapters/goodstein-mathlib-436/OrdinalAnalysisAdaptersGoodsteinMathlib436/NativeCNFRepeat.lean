import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeGoodsteinPositional
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding.Model
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem repeatNonzero (k e r:M) (nz:k≠Z): repeatM k e r≠Z:=by
  rw [←pos nz,repeatSucc,consN];exact Equations.nz _

theorem repeatHead (k e r:M)(nz:k≠Z): F (P (repeatM k e r))=e:=by
  rw [←pos nz,repeatSucc,consN,predS,fstPair]

def HeadBelow (e r:M):Prop := r=Z∨lessM (F (P r)) e=O

theorem lessOfHeads (e r f s:M)(h:lessM e f=O):lessM (consN e r) (consN f s)=O:=by
  have ne:e≠f:=by intro z;rw [z,lessIrreflexive] at h;exact Equations.nz _ h.symm
  rw [lessCons,ite_eq_right ne,h]

theorem belowRepeat (e r s k:M)(h:HeadBelow e r)(nz:k≠Z):
    lessM r (repeatM k e s)=O:=by
  rcases h with z|h
  · rw [z,lessZeroLeft _ (repeatNonzero _ _ _ nz)]
  · by_cases z:r=Z
    · rw [z,lessZeroLeft _ (repeatNonzero _ _ _ nz)]
    · rw [←pos nz,repeatSucc,consParts r z]
      exact lessOfHeads _ _ _ _ h

theorem repeatLessSame (k e r s:M):lessM (repeatM k e r) (repeatM k e s)=lessM r s:=by
  refine Model.induction (fun i=>lessM (repeatM i e r) (repeatM i e s)=lessM r s)
    (by unfold lessM repeatM;pra_matrix) ?_ ?_ k
  · rw [repeatZero,repeatZero]
  · intro j ih;rw [repeatSucc,repeatSucc,lessCons,ite_eq_left rfl,ih]

theorem repeatAdd (a b e r:M):repeatM (a⊕ₚb) e r=repeatM a e (repeatM b e r):=by
  refine Model.induction (fun i=>repeatM (i⊕ₚb) e r=repeatM i e (repeatM b e r))
    (by unfold repeatM;pra_matrix) ?_ ?_ a
  · rw [addZero,repeatZero]
  · intro i ih;rw [addSucc,repeatSucc,repeatSucc,ih]

theorem repeatLessCount (a b e r s:M)(h:a<ₚb)(hr:HeadBelow e r):
    lessM (repeatM a e r) (repeatM b e s)=O:=by
  have le:a≤ₚb:=leTrans (leStep _) h
  have eq:=invSub a b le
  have nz:b⊖ₚa≠Z:=by rw [ltDiff h];exact Equations.nz _
  rw [←eq,repeatAdd,repeatLessSame]
  exact belowRepeat e r s _ hr nz

theorem repeatValid (k e r:M)(ev:validM e=O)(rv:validM r=O)(hb:HeadBelow e r) :
    validM (repeatM k e r)=O:=by
  have test:∀ i:M,validM (repeatM i e r)=O := by
    refine Model.induction (fun i=>validM (repeatM i e r)=O)
      (by unfold validM repeatM;pra_matrix) ?_ ?_
    · rw [repeatZero];exact rv
    · intro i ih
      rw [repeatSucc,validCons,ev,ih]
      simp only [show (O:M)≠Z from Equations.nz _,ite_false]
      by_cases nz:i=Z
      · rw [nz,repeatZero]
        rcases hb with z|lt
        · rw [ite_eq_left z]
        · by_cases z:r=Z
          · rw [ite_eq_left z]
          · rw [ite_eq_right z]
            have h:=pairOrderM e (F (P r))
            rw [PairOrder,ite_eq_right (fun eq=>by rw [eq,lessIrreflexive] at lt;exact Equations.nz _ lt.symm)] at h
            rcases h with ⟨_,k⟩|⟨k,_⟩
            · rw [lt] at k;exact False.elim (Equations.nz _ k)
            · rw [ite_eq_left k]
      · rw [ite_eq_right (repeatNonzero _ _ _ nz),repeatHead _ _ _ nz,lessIrreflexive,ite_eq_left rfl]
  exact test k

#print axioms repeatLessCount
#print axioms repeatValid
end OrdinalProperties.Goodstein.Model
