import PASigmaReceiptModel436.ReceiptShape
import OrdinalAnalysisAdaptersPAModel436.PAModelFresh
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
local notation "⟦" f "," n "⟧" => at1 f n

/-- Every actual accepted receipt, even at a nonstandard code, carries a
valid raw original PA formula at its root and at every recursive child.
This is needed before applying numeral or variable proof-code substitution. -/
theorem acceptedFormHeight (r:M) (h:acceptedM r) : at1 formHeightPR ⟦form I,r⟧≠Z := by
  have all : ∀ r:M, acceptedM r→at1 formHeightPR ⟦form I,r⟧≠Z := by
    apply strongQF (fun r=>acceptedM r→at1 formHeightPR ⟦form I,r⟧≠Z) (by unfold acceptedM;pra_matrix)
    intro r ih hr
    rcases acceptedShape r hr with ⟨l,n,t,u,_,_,f,ht,hu⟩|⟨d,a,b,_,_,f,al,aa,bl,ba⟩|⟨x,v,a,_,_,f,al,aa⟩|⟨x,b,a,rows,_,_,f,ht,fresh,al,aa⟩
    · have hz (v:M)(h:Z<ₚ v):v≠Z := fun e=>noSuccZ _ (e ▸ h)
      have ht' := hz _ ht
      have hu' := hz _ hu
      rw [f]
      cases l <;> cases n <;> simp only [atomRawM,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false]
      · rw [formAtom _ _ 0 (Or.inl rfl),bPos];exact ⟨ht',hu'⟩
      · rw [formNeg,formAtom _ _ 0 (Or.inl rfl),uPos,bPos];exact ⟨ht',hu'⟩
      · rw [formAtom _ _ 1 (Or.inr rfl),bPos];exact ⟨ht',hu'⟩
      · rw [formNeg,formAtom _ _ 1 (Or.inr rfl),uPos,bPos];exact ⟨ht',hu'⟩
    · have ha:=ih a al aa
      have hb:=ih b bl ba
      rw [f]
      cases d <;> simp only [binRawM,ite_true,ite_false,Bool.false_eq_true,Bool.true_eq_false]
      · rw [formNeg,formImp,formNeg,uPos,bPos,uPos];exact ⟨ha,hb⟩
      · rw [formImp,formNeg,bPos,uPos];exact ⟨ha,hb⟩
    · rw [f,formNeg,formAll,formNeg,uPos,uPos,uPos]
      exact ih a al aa
    · have hb : at1 termHeightPR b≠Z:=fun e=>noSuccZ _ (e ▸ ht)
      have ha:=ih a al aa
      rw [f,allRawM,formAll,formImp,formAtom _ _ 1 (Or.inr rfl),termVar,uPos,bPos,bPos]
      exact ⟨⟨Equations.nz _,hb⟩,ha⟩
  exact all r h
/-- The formula read from an admitted receipt is a canonical accepted
source-form code in every model of the actual primitive-recursive syntax. -/
theorem acceptedCanonicalForm (r:M) (h:acceptedM r) :
    PALogic.Spec.PA.NumericSyntax.Model.VForm
      (canonFN (at1 (form I) r)) :=
  (canonFValid _).mpr (acceptedFormHeight r h)

#print axioms acceptedFormHeight
#print axioms acceptedCanonicalForm
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
