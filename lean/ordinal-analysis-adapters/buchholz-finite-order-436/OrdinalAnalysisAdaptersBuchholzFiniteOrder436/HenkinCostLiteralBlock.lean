import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostPRCompare
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical
namespace ClassicalBuchholz.DecoratedWordNumeric
open Aperture.Bridge Aperture.Code FiniteTrace.LazyNumeric

def rootValidPR (e : Nat) : PR 1 :=
  chooseZero (two followPR (inc (mkPR 1 [numPR e])) (one (mapAllPR eraseDecoratedPR) (.proj 0)))
    .zero (inc .zero)

def costBlockPR (e : Nat) (r : PR 3) : PR 3 :=
  chooseZero (one (rootValidPR e) (.proj 1)) .zero
    (chooseZero (one (rootValidPR e) (.proj 2)) .zero (costHistoryPR r))

end ClassicalBuchholz.DecoratedWordNumeric

namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinDecoratedWords FiniteOrderAnalysis.HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteTrace.LazyNumeric
open Aperture.PRA (Z O at1 at3)
noncomputable section
variable {B : Base}

theorem rootValidExact (e : Nat) (w : Q B) :
    at1 (rootValidPR e) w=O↔decoratedFollowM (Aperture.PRA.S (rootCostM (Aperture.PRA.lit e))) w≠Z := by
  unfold rootValidPR at1
  simp only [Aperture.PRA.chooseE,condIf,Aperture.PRA.twoE,Aperture.PRA.oneE,Aperture.PRA.incE,mkPRE,
    List.map_cons,List.map_nil,numPRE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
    Aperture.PRA.Equations.zero]
  change (if decoratedFollowM (Aperture.PRA.S (rootCostM (Aperture.PRA.lit e))) w=Z then Z else O)=O↔_
  by_cases h : decoratedFollowM (Aperture.PRA.S (rootCostM (Aperture.PRA.lit e))) w=Z
  · simp [h,show (Z:Q B)≠O from (Aperture.PRA.Equations.nz (Z:Q B)).symm]
  · simp [h]

theorem costBlockExact (e : Nat) (r : PR 3) (p y x : Q B) :
    at3 (costBlockPR e r) p y x=O ↔
      at1 (rootValidPR e) y≠Z ∧ at1 (rootValidPR e) x≠Z ∧ at3 (costHistoryPR r) p y x=O := by
  unfold costBlockPR at3
  simp only [Aperture.PRA.chooseE,condIf,Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Aperture.PRA.Equations.zero]
  by_cases hy : at1 (rootValidPR e) y=Z <;> by_cases hx : at1 (rootValidPR e) x=Z <;>
    simp [hy,hx,show (Z:Q B)≠O from (Aperture.PRA.Equations.nz (Z:Q B)).symm]

theorem rootValidNonzero (e : Nat) (w : Q B) :
    at1 (rootValidPR e) w≠Z→decoratedFollowM (Aperture.PRA.S (rootCostM (Aperture.PRA.lit e))) w≠Z := by
  intro h e'
  apply h
  unfold rootValidPR at1
  simp only [Aperture.PRA.chooseE,condIf,Aperture.PRA.twoE,Aperture.PRA.oneE,Aperture.PRA.incE,mkPRE,
    List.map_cons,List.map_nil,numPRE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
    Aperture.PRA.Equations.zero]
  change (if decoratedFollowM (Aperture.PRA.S (rootCostM (Aperture.PRA.lit e))) w=Z then Z else O)=Z
  rw [ite_eq_left e']

theorem gradeZeroLiteralBlock (cert : FiniteTrace.OperatorCertificate.Cert) {a : Aperture.Tier.Ty}
    (hc : FiniteTrace.OperatorCertificate.infer 0 [] cert=some a)
    {R : Q B→Q B→Prop} (rv : BinaryVisible B R) (wf : NoBad B R)
    (lin : RelativeCompare.LinearBase R) (r : PR 3) (p : Q B)
    (hb : ∀ a b,R a b↔at3 r p a b=O) :
    NoBad B (fun y x=>at3 (costBlockPR
      (exprCode (FiniteTrace.StructuralMajorant.emit (FiniteTrace.OperatorCertificate.source cert))) r) p y x=O) := by
  let e:=exprCode (FiniteTrace.StructuralMajorant.emit (FiniteTrace.OperatorCertificate.source cert))
  obtain ⟨M⟩:=membershipExists (B:=B)
  obtain ⟨C⟩:=lexExists false rv
  obtain ⟨D⟩:=lexExists true (markBeforeVisible C)
  let P : Q B→Prop := fun _=>True
  have wf' : NoBad B (Restrict P R) := NoBad.mono wf (fun _ _ h=>h.2.2)
  have h:=gradeZeroConcreteTrie M (trueVisible B) wf' C D cert hc
  apply NoBad.mono h
  intro y x hxy
  obtain ⟨hy,hx,hl⟩:=(costBlockExact e r p y x).mp hxy
  exact ⟨⟨fun _ _=>.inr (fun _ _=>trivial),rootValidNonzero e y hy⟩,
    ⟨fun _ _=>.inr (fun _ _=>trivial),rootValidNonzero e x hx⟩,
    (costHistoryExact C D r p hb lin y x).mpr hl⟩

#print axioms gradeZeroLiteralBlock
end
end FiniteOrderAnalysis.HenkinCostAccessibility
