import OrdinalAnalysisAdaptersBuchholzPRA436.LegalModel
import OrdinalAnalysisAdaptersBuchholzPRA436.BuchholzOrderPRA

/-! The actual finite-ID structural arithmetic matrices, in object PRA.
Free variable numbering is the de Bruijn numbering of RowStructuralArithmetic. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.PRAModel
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open Aperture.PRA.Object
open Buchholz.PRAModel
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
omit [Ops M] [Aperture.PRA.Model M] in
private theorem push0 {n : Nat} (x : M) (v : Fin n→M) : push x v 0=x := rfl
omit [Ops M] [Aperture.PRA.Model M] in
private theorem push1 {n : Nat} (x y : M) (v : Fin n→M) : push x (push y v) 1=y := rfl

theorem natLTTagModel (u t : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit 13) (consN u (consN t Z))=Aperture.PRA.O ↔ u<ₚ t := by
  rw [extendedLiteral 13 _ (by decide)]
  change at2 (packedBinaryPredPR (ltIf (.proj 0) (.proj 1) (inc .zero) .zero)) _ Z=Aperture.PRA.O ↔ _
  rw [packedBinaryPredModel]
  unfold at2
  by_cases h : u<ₚ t
  · rw [ltIfYes]
    · rw [incE,Equations.zero]
      exact iff_of_true rfl h
    · simpa only [Equations.proj,push0,push1] using h
  · rw [ltIfNo]
    · rw [Equations.zero]
      exact iff_of_false (fun e=>Equations.nz _ e.symm) h
    · simp only [Equations.proj,push0,push1]
      exact (leOrLt t u).resolve_right h

theorem fullGenTagModel (i t u : M) :
    at2 (extendedCheckPR prefixOtherPR) (lit 14) (consN t (consN i (consN u Z)))=Aperture.PRA.O ↔
      at3 Buchholz.generatorPR t i u=Aperture.PRA.O := by
  rw [extendedLiteral 14 _ (by decide)]
  change at2 (packedTernaryPredPR Buchholz.generatorPR) _ Z=Aperture.PRA.O ↔ _
  unfold at2 packedTernaryPredPR
  simp only [threeE,headE,tailE,Equations.proj,push0,headCons,tailCons]

def legalFm (t : Tm) : Fm := .eq (.one Buchholz.legalPR t) (.succ .zero)
def ofm (i : Nat) (t : Tm) : Fm := .eq (.two Buchholz.OPR (litTm i) t) (.succ .zero)
def ffm (i : Nat) (t u : Tm) : Fm := .eq (.three Buchholz.firstGeneratorPR t (litTm i) u) (.succ .zero)
def gfm (i : Nat) (t u : Tm) : Fm := tagFm 14 [t,litTm i,u]
def natltfm (u t : Tm) : Fm := tagFm 13 [u,t]
omit [Aperture.PRA.Model M] in
theorem legalFmHolds (ν : Nat→M) (t : Tm) :
    (legalFm t).holds ν ↔ at1 Buchholz.legalPR (t.val ν)=Aperture.PRA.O := by
  simp only [legalFm,Fm.holds,Tm.valOne,Tm.valSucc,Tm.valZero]
  rfl

omit [Aperture.PRA.Model M] in
theorem ofmHolds (ν : Nat→M) (i : Nat) (t : Tm) :
    (ofm i t).holds ν ↔ at2 Buchholz.OPR (lit i) (t.val ν)=Aperture.PRA.O := by
  simp only [ofm,Fm.holds,Tm.valTwo,Tm.valSucc,Tm.valZero,litTmVal]
  rfl

omit [Aperture.PRA.Model M] in
theorem ffmHolds (ν : Nat→M) (i : Nat) (t u : Tm) :
    (ffm i t u).holds ν ↔ at3 Buchholz.firstGeneratorPR (t.val ν) (lit i) (u.val ν)=Aperture.PRA.O := by
  simp only [ffm,Fm.holds,Tm.valThree,Tm.valSucc,Tm.valZero,litTmVal]
  rfl

theorem gfmHolds (ν : Nat→M) (i : Nat) (t u : Tm) :
    (gfm i t u).holds ν ↔ at3 Buchholz.generatorPR (t.val ν) (lit i) (u.val ν)=Aperture.PRA.O := by
  simp only [gfm,tagFm,Fm.holds,tagTmVal,packTmCons,packTmNil,litTmVal,Tm.valSucc,Tm.valZero]
  exact fullGenTagModel _ _ _

theorem natltfHolds (ν : Nat→M) (u t : Tm) :
    (natltfm u t).holds ν ↔ u.val ν<ₚ t.val ν := by
  simp only [natltfm,tagFm,Fm.holds,tagTmVal,packTmCons,packTmNil,Tm.valSucc,Tm.valZero]
  exact natLTTagModel _ _

private theorem nonzero {v : M} (h : v=Aperture.PRA.O) : v≠Z := fun e=>Equations.nz Z (h.symm.trans e)

theorem fLegalDerives (j : Nat) :
    Aperture.PRA.Object.Derives plain [] (.imp (legalFm (.var 1)) (.imp
      (ffm j (.var 1) (.var 0)) ((legalFm (.var 0)).conj (ofm j (.var 0))))) := by
  apply complete
  intro M o m _ ν _
  simp only [Fm.holds,Fm.holdsConj,legalFmHolds,ffmHolds,ofmHolds,varTmVal]
  intro h hg
  exact firstGeneratorLegal _ _ _ (nonzero h) (nonzero hg)

theorem fCodeDerives (j : Nat) :
    Aperture.PRA.Object.Derives plain [] (.imp (ffm j (.var 1) (.var 0)) (natltfm (.var 0) (.var 1))) := by
  apply complete
  intro M o m _ ν _
  simp only [Fm.holds,ffmHolds,natltfHolds,varTmVal]
  intro h
  exact generatorBound _ _ _ (generatorIncludesFirst _ _ _ (nonzero h))

theorem fNestedDerives (l j : Nat) (hl : l<j) :
    Aperture.PRA.Object.Derives plain [] (.imp (ffm j (.var 2) (.var 1))
      (.imp (ffm l (.var 1) (.var 0)) (ffm l (.var 2) (.var 0)))) := by
  apply complete
  intro M o m _ ν _
  simp only [Fm.holds,ffmHolds,varTmVal]
  intro h k
  exact (firstGeneratorBool _ _ _).resolve_left
    (firstGeneratorNested _ _ _ _ _ (litLt l j hl) (nonzero h) (nonzero k))

theorem fBelowDerives (i j : Nat) (hij : i≤j) :
    Aperture.PRA.Object.Derives plain [] (.imp (ofm i (.var 1))
      (.imp (ffm j (.var 1) (.var 0)) (compareFm (.var 0) (.var 1)))) := by
  apply complete
  intro M o m _ ν _
  simp only [Fm.holds,ofmHolds,ffmHolds,compareFm,Tm.valTwo,Tm.valSucc,Tm.valZero,varTmVal]
  exact firstBelow _ _ _ _ (litLe i j hij)

theorem oMonoDerives (i j : Nat) (hij : i≤j) :
    Aperture.PRA.Object.Derives plain [] (.imp (ofm i (.var 0)) (ofm j (.var 0))) := by
  apply complete
  intro M o m _ ν _
  simp only [Fm.holds,ofmHolds,varTmVal]
  exact OPRMono _ _ _ (litLe i j hij)

theorem fGZeroDerives (j : Nat) :
    Aperture.PRA.Object.Derives plain [] (.imp (ffm j (.var 1) (.var 0)) (gfm 0 (.var 1) (.var 0))) := by
  apply complete
  intro M o m _ ν _
  simp only [Fm.holds,ffmHolds,gfmHolds,varTmVal]
  intro h
  exact (generatorBool _ _ _).resolve_left
    (generatorMono _ _ _ _ (litLe 0 j (Nat.zero_le j)) (generatorIncludesFirst _ _ _ (nonzero h)))

theorem gZeroNestedDerives :
    Aperture.PRA.Object.Derives plain [] (.imp (gfm 0 (.var 2) (.var 1))
      (.imp (gfm 0 (.var 1) (.var 0)) (gfm 0 (.var 2) (.var 0)))) := by
  apply complete
  intro M o m _ ν _
  simp only [Fm.holds,gfmHolds,varTmVal]
  intro h k
  exact (generatorBool _ _ _).resolve_left (generatorZeroNested _ _ _ (nonzero h) (nonzero k))

theorem gZeroBelowDerives :
    Aperture.PRA.Object.Derives plain [] (.imp (ofm 0 (.var 1))
      (.imp (gfm 0 (.var 1) (.var 0)) (compareFm (.var 0) (.var 1)))) := by
  apply complete
  intro M o m _ ν _
  simp only [Fm.holds,ofmHolds,gfmHolds,compareFm,Tm.valTwo,Tm.valSucc,Tm.valZero,varTmVal]
  intro h k
  exact (OPRModel _ _).mp h _ (nonzero k)

#print axioms fLegalDerives
#print axioms fCodeDerives
#print axioms fNestedDerives
#print axioms fBelowDerives
#print axioms oMonoDerives
#print axioms fGZeroDerives
#print axioms gZeroNestedDerives
#print axioms gZeroBelowDerives
end ParameterFreeReaders.ObjectID.PRAModel
