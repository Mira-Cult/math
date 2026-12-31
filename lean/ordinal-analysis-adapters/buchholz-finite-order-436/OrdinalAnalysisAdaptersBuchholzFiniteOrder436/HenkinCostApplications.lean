import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostAccessibility
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinRootAccessibility FiniteOrderAnalysis.HenkinPRAModel
open FiniteTrace.LazyNumeric Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA (Z O)
noncomputable section
variable {B : Base}

abbrev Head (v : Q B) := nodeM 0 [v]
abbrev HeadCall (f x : Q B) := nodeM 3 [Head f,Head x]
abbrev Invoke (f x : Q B) := nodeM 3 [f,x]
abbrev Member (h i : Q B) := nodeM 5 [h,i]
abbrev Join (h : Q B) := nodeM 3 [h]
abbrev FamilyApply (h x : Q B) := nodeM 1 [h,x]

/-- Goodness of a call depends on the actual first-halting values of
its operands, even for nonstandard receipts in the same diagram. -/
theorem callTransferGood {fd xd fd' xd' f x rf rx rf' rx' : Q B}
    (hf : verifyM rf fd=Aperture.PRA.S f) (hx : verifyM rx xd=Aperture.PRA.S x)
    (hf' : verifyM rf' fd'=Aperture.PRA.S f) (hx' : verifyM rx' xd'=Aperture.PRA.S x)
    (h : CostGood (nodeM 3 [fd,xd])) : CostGood (nodeM 3 [fd',xd']) := by
  apply callGood fd' xd' f x rf' rx' hf' hx'
  intro i d hd
  apply goodChild h
  exact ⟨i,nodeM 0 [rf,rx],(nextCallKnownM hf hx).trans hd⟩

theorem closureCallGood (b env x : Q B) (h : CostGood (nodeM 2 [b,consN x env])) :
    CostGood (HeadCall (nodeM 0 [b,env]) x) := by
  apply callGood _ _ _ _ Z Z (headReceiptM _) (headReceiptM _)
  intro i d hd
  rcases callClosureCasesM hd with rfl|rfl
  · exact h
  · exact oneGood

theorem numCallGood (n x : Q B) : CostGood (HeadCall (nodeM 1 [n]) x) := by
  apply callGood _ _ _ _ Z Z (headReceiptM _) (headReceiptM _)
  intro i d hd
  rw [callNumNoChildM] at hd
  exact False.elim (Aperture.PRA.Equations.nz _ hd.symm)

theorem joinCallGood (h x : Q B) (hg : CostGood (nodeM 4 [h,x])) :
    CostGood (HeadCall (Join h) x) := by
  apply callGood _ _ _ _ Z Z (headReceiptM _) (headReceiptM _)
  intro i d hd
  rcases callJoinCasesM hd with rfl|rfl
  · exact hg
  · exact oneGood

def Applies (P : Q B→Prop) (f x : Q B) : Prop :=
  CostGood (HeadCall f x) ∧ ∃ r v,verifyM r (Invoke f x)=Aperture.PRA.S v∧P v

def Candidate (P : Q B→Prop) : Prop :=
  (∀ v,P v→v≠Z) ∧
    ∀ h,(∀ n,∃ r v,verifyM r (Member h n)=Aperture.PRA.S v∧P v)→P (Join h)

def Arrow (P Q : Numerics.Q B→Prop) (f : Numerics.Q B) : Prop :=
  f≠Z ∧ ∀ x,P x→Applies Q f x

theorem arrowCandidate {P Q : Numerics.Q B→Prop} (hQ : Candidate Q) : Candidate (Arrow P Q) := by
  refine ⟨fun _ h=>h.1,?_⟩
  intro h hm
  refine ⟨by unfold Join nodeM; exact Aperture.PRA.Equations.nz _,?_⟩
  intro x hx
  have H (n : Numerics.Q B) : ∃ r f r' y,
      verifyM r (Member h n)=Aperture.PRA.S f ∧
      verifyM r' (Invoke f x)=Aperture.PRA.S y ∧
      CostGood (HeadCall f x) ∧ Q y := by
    obtain ⟨r,f,hf,hP⟩:=hm n
    obtain ⟨g,r',y,hy,hQ⟩:=hP.2 x hx
    exact ⟨r,f,r',y,hf,hy,g,hQ⟩
  have hg : CostGood (nodeM 4 [h,x]) := by
    apply familyGood
    intro n
    obtain ⟨r,f,r',y,hf,hy,hg,hQ⟩:=H n
    exact callTransferGood (headReceiptM f) (headReceiptM x) hf (headReceiptM x) hg
  refine ⟨joinCallGood h x hg,O,Join (FamilyApply h x),joinReceiptM h x,?_⟩
  apply hQ.2
  intro n
  obtain ⟨r,f,r',y,hf,hy,hg,hP⟩:=H n
  exact ⟨_,y,memberReceiptM hf hy,hP⟩

#print axioms callTransferGood
#print axioms arrowCandidate
end
end FiniteOrderAnalysis.HenkinCostAccessibility
