import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostVisible
import FiniteOrderCollapsing.PRA.CostIteratorCases
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteTrace.LazyNumeric Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA (Z O)
noncomputable section
variable {B : Base}

abbrev IterDescriptor (n f x : Q B) := nodeM 4 [n,f,Head x]
abbrev IterValue (n f : Q B) := nodeM 2 [n,f]

def Iterates (P : Q B→Prop) (f x n : Q B) : Prop :=
  ∃ r v,verifyM r (IterDescriptor n f x)=Aperture.PRA.S v∧P v

theorem iteratesVisible {P : Q B→Prop} (hp : UnaryVisible B P) (f x : Q B) :
    UnaryVisible B (Iterates P f x) := by
  intro Y a n hr tn
  apply someQ
  let r:=Term.here B a
  apply someQ
  let v:=Term.here B (ext .nat a)
  let hs:=(hr.next .nat).next .nat
  exact Form.conj (verifySeen r.old (node3Seen 4 tn.old.old (Term.fixed hs f)
    (node1Seen 0 (Term.fixed hs x))) v) (hp hs v)

/-- The original internal iteration descriptor terminates on every
internally finite count. The induction predicate has an actual source
formula witness through iteratesVisible. -/
theorem iterates {P : Q B→Prop} (hp : UnaryVisible B P) (f x : Q B)
    (hf : Arrow P P f) (hx : P x) (n : Q B) : Iterates P f x n := by
  apply inductionQ (unaryPredicate (iteratesVisible hp f x))
  · exact ⟨O,x,by simpa only [zeroExact] using (iterZeroReceiptM f x),hx⟩
  · intro j ih
    obtain ⟨r,y,hy,hyP⟩:=ih
    obtain ⟨hg,a,z,hz,hzP⟩:=hf.2 y hyP
    refine ⟨(r ⊕ₚ a) ⊕ₚ Aperture.PRA.lit 4,z,?_,hzP⟩
    rw [←succExact B j]
    exact iterReceiptM hy hz

theorem iterCallGood {P : Q B→Prop} (hp : UnaryVisible B P) (f x : Q B)
    (hf : Arrow P P f) (hx : P x) (n : Q B) : CostGood (HeadCall (IterValue n f) x) := by
  apply callGood _ _ _ _ Z Z (headReceiptM _) (headReceiptM _)
  intro i d hd
  rcases callIterChildCasesM hd with rfl|⟨j,_,rfl⟩
  · exact oneGood
  · obtain ⟨r,y,hy,hyP⟩:=iterates hp f x hf hx j
    obtain ⟨hg,a,z,hz,hzP⟩:=hf.2 y hyP
    exact callTransferGood (headReceiptM f) (headReceiptM y) (headReceiptM f) hy hg

theorem iterValueArrow {P : Q B→Prop} (hp : UnaryVisible B P) (n f : Q B)
    (hf : Arrow P P f) : Arrow P P (IterValue n f) := by
  refine ⟨by unfold IterValue nodeM; exact Aperture.PRA.Equations.nz _,?_⟩
  intro x hx
  obtain ⟨r,v,hv,hP⟩:=iterates hp f x hf hx n
  exact ⟨iterCallGood hp f x hf hx n,_,v,iteratorReceiptM hv,hP⟩

/-- Every internal Church numeral has the universally quantified
iteration behaviour at each source-visible predicate. -/
theorem numeralArrow {P : Q B→Prop} (hp : UnaryVisible B P) (n : Q B) :
    Arrow (Arrow P P) (Arrow P P) (nodeM 1 [n]) := by
  refine ⟨by unfold nodeM; exact Aperture.PRA.Equations.nz _,?_⟩
  intro f hf
  exact ⟨numCallGood n f,O,IterValue n f,numReceiptM n f,iterValueArrow hp n f hf⟩

#print axioms iterates
#print axioms iterCallGood
#print axioms numeralArrow
end
end FiniteOrderAnalysis.HenkinCostAccessibility
