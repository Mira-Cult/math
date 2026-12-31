import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeNumericScan
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativeNumericCompare
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullNumeric.ModelSyntax (node rawCases nodeNonzero nodeArg nodeTail)
noncomputable section
variable {B : Base}
open Aperture.PRA (at2 at3)
namespace ScanSpec.Scan

theorem exactPR {S : ScanSpec B} (C : S.Scan) (take enter emit : PR 2)
    (takeExact : ∀ i j,S.take i j↔at2 take i j=Aperture.PRA.O)
    (enterExact : ∀ i j,S.enter i j↔at2 enter i j=Aperture.PRA.O)
    (emitExact : ∀ j a,S.emit j a=at2 emit j a) :
    ∀ w i q,C.contains i w q↔ClassicalBuchholz.RelativeNumeric.ModelSyntax.scan take enter emit w i q=Aperture.PRA.O := by
  let scan : Q B→Q B→Q B→Q B := ClassicalBuchholz.RelativeNumeric.ModelSyntax.scan take enter emit
  have nz : (Aperture.PRA.Z : Q B)≠Aperture.PRA.O := by
    rw [Aperture.PRA.O,succExact,zeroExact]
    exact (S_ne_zero _).symm
  apply strongInduction (P:=fun w=>∀ i q,C.contains i w q↔scan w i q=Aperture.PRA.O)
  · apply allQ;apply allQ
    let h:=((root.next .nat).next .nat).next .nat
    let w:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let i:=(Term.here B (ext .nat base)).old (s:=.nat)
    let q:=Term.here B (ext .nat (ext .nat base))
    let v:=C.visible h i w q
    let c:=same (termAt3 (ClassicalBuchholz.RelativeNumeric.scanPR take enter emit) w i q)
      (Term.fixed h (Aperture.PRA.O : Q B))
    exact (Form.conj (Form.arr v c) (Form.arr c v)).iffOf (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)
  · intro w ih i q
    rcases rawCases w with e|⟨j,a,t,e⟩
    · subst w
      unfold scan
      rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.scanZero]
      rw [zeroExact]
      have nz0 : (0 : Q B)≠Aperture.PRA.O := by simpa only [zeroExact] using nz
      simp [C.zero,nz0]
    · subst w
      have hT:=ih t ((packedLT _ _).mp (nodeTail j a t)) i q
      have hA:=ih a ((packedLT _ _).mp (nodeArg j a t)) i q
      unfold scan
      rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.scanNode,C.onNode,hT,hA,takeExact,enterExact,emitExact]
      unfold scan
      by_cases ht : scan t i q=Aperture.PRA.O
      · simp [ht,scan]
      · by_cases hm : at2 take i j=Aperture.PRA.O∧at2 emit j a=q
        · simp [ht,hm,scan]
        · by_cases he : at2 enter i j=Aperture.PRA.O
          · simp [ht,hm,he,scan]
          · simp [ht,hm,he,nz,scan]
#print axioms exactPR
theorem valueBound {S : ScanSpec B} (C : S.Scan)
    (emitBound : ∀ i j a t,S.take i j→S.emit j a<node j a t) :
    ∀ w i q,C.contains i w q→q<w := by
  apply strongInduction (P:=fun w=>∀ i q,C.contains i w q→q<w)
  · apply allQ;apply allQ
    let h:=((root.next .nat).next .nat).next .nat
    let w:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
    let i:=(Term.here B (ext .nat base)).old (s:=.nat)
    let q:=Term.here B (ext .nat (ext .nat base))
    exact Form.arr (C.visible h i w q) (seenLt q w)
  · intro w ih i q h
    rcases rawCases w with e|⟨j,a,t,e⟩
    · rw [e,zeroExact] at h
      exact (C.zero i q h).elim
    · subst w
      rcases (C.onNode _ _ _ _ _).mp h with h|⟨h,e⟩|⟨h,ha⟩
      · have lt: t<node j a t := (packedLT _ _).mp (nodeTail j a t)
        exact Numerics.lt_trans (ih t lt i q h) lt
      · exact e ▸ emitBound i j a t h
      · have lt:a<node j a t := (packedLT _ _).mp (nodeArg j a t)
        exact Numerics.lt_trans (ih a lt i q ha) lt
#print axioms valueBound
end ScanSpec.Scan

end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

