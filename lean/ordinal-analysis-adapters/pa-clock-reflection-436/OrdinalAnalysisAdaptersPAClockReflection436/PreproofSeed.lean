import OrdinalAnalysisAdaptersPAClockReflection436.PreproofMetadata
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model OrdinalProperties.Goodstein.Coded
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local irreducible] checkedPR
/-- A source seed keeps the actual original canonical Hilbert certificate
and canonical formula code, together with independent resource M and
declared cut upper bound k. The latter is deliberately not asserted to
be the actual proper sequent calculus cut rank until the Hilbert-to-
sequent compiler has been supplied. -/
def seedOrdinal {k:Nat}(d:PR k):PR k:=
  three Aperture.PRA.LiteralDiagonal.copiesPR (inc (add (one first d) (one first d))) (inc (pair .zero .zero)) .zero
def seedPR : PR 4 :=
  node .zero (inc (pair (positivePR (one second (.proj 1))) (one absentRangePR (.proj 2))))
    (seedOrdinal (.proj 0)) (.proj 3) .zero (pair (.proj 0) (.proj 1)) (.proj 2) .zero .zero
def seedSourceCheck : PR 1:=two checkedPR (one first dataP) (one second dataP)
def seedAccepted (p:M):Prop:=at1 seedSourceCheck p=O
def at4(p:PR 4)(a b c d:M):M:=eval p (push a (push b (push c (push d Fin.elim0))))
theorem seedExact (d f m k:M):
    at4 seedPR d f m k=nodeM Z
      (consN (pairN Z (G f)) (absentRangeM m))
      (copiesM (S (F d⊕ₚF d)) (consN Z Z) Z) k Z (pairN d f) m Z Z := by
  unfold seedPR at4 seedOrdinal positivePR
  simp only [nodeExact,Equations.zero,Equations.proj,incE,pairE,oneE,twoE,
    Aperture.PRA.Packed.Parametric.threeEActual,Aperture.PRA.addE,fE,gE]
  rfl
theorem seedSourceAcceptance (d f m k:M):
    seedAccepted (at4 seedPR d f m k)↔at2 checkedPR d f=O := by
  rw [seedExact]
  have fields:=nodeFields (Z:M) (consN (pairN Z (G f)) (absentRangeM m))
    (copiesM (S (F d⊕ₚF d)) (consN Z Z) Z) k Z (pairN d f) m Z Z
  obtain ⟨_,_,_,_,_,h,_,_,_⟩:=fields
  unfold seedAccepted seedSourceCheck at1
  rw [twoE,oneE,oneE,fE,gE]
  change at2 checkedPR (F (at1 dataP _)) (G (at1 dataP _))=O↔_
  rw [h,fstPair,sndPair]
theorem seedFields (d f m k:M):
    let p:=at4 seedPR d f m k
    endM p=consN (pairN Z (G f)) (absentRangeM m)∧ordM p=copiesM (S (F d⊕ₚF d)) (consN Z Z) Z∧cutM p=k∧accM p=Z := by
  dsimp only
  rw [seedExact]
  obtain ⟨_,he,ho,hc,ha,_⟩:=nodeFields (Z:M) (consN (pairN Z (G f)) (absentRangeM m)) (copiesM (S (F d⊕ₚF d)) (consN Z Z) Z) k Z (pairN d f) m Z Z
  exact ⟨he,ho,hc,ha⟩
#print axioms seedSourceAcceptance
#print axioms seedFields
end PALogic.Spec.PA.Signed.Preproof
