import OrdinalAnalysisAdaptersPAClockReflection436.ReceiptExponent
import OrdinalAnalysisAdaptersPAClockReflection436.MPSourceRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
local notation "oneOrd" => consN (Z:M) Z

/-- Literal CNF for ω*m+n. Coefficients are numerical data, so this
presentation applies in every (including nonstandard) PRA model. -/
def rankPR : PR 2 :=
  three Aperture.PRA.LiteralDiagonal.copiesPR (.proj 0) (inc (pair .zero .zero))
    (three Aperture.PRA.LiteralDiagonal.copiesPR (.proj 1) .zero .zero)
def rank (m n:M):M := at2 rankPR m n

theorem rankExact (m n:M):rank m n=copiesM m oneOrd (copiesM n Z Z) := by
  unfold rank rankPR at2
  simp only [Aperture.PRA.Packed.Parametric.threeEActual,Equations.proj,Equations.zero,incE,pairE]
  rfl

theorem rankZero (n:M):rank Z n=copiesM n Z Z := by rw [rankExact,copiesZero]
theorem rankSucc (m n:M):rank (S m) n=consN oneOrd (rank m n) := by rw [rankExact,copiesSucc,rankExact]
theorem rankZeroTail (m:M):rank m Z=copiesM m oneOrd Z := by rw [rankExact,copiesZero]

theorem copiesAppend (m a r:M):appendM (copiesM m a Z) r=copiesM m a r := by
  apply Model.induction (fun m=>appendM (copiesM m a Z) r=copiesM m a r)
    (by unfold appendM copiesM; pra_matrix)
  · rw [copiesZero,copiesZero,appendZero]
  · intro m ih; rw [copiesSucc,copiesSucc,appendCons,ih]

theorem rankAppendForm (m n:M):rank m n=appendM (rank m Z) (rank Z n) := by
  rw [rankZeroTail,rankZero,copiesAppend,rankExact]

theorem rankAppendFinite (m n k:M):appendM (rank m n) (rank Z k)=rank m (n⊕ₚk) := by
  rw [rankAppendForm m n,appendAssoc,rankZero,rankZero,appendCopiesSelf,addComm,
    rankAppendForm m (n⊕ₚk),rankZero]

theorem rankAppendOmega (m j n:M):appendM (rank m Z) (rank j n)=rank (m⊕ₚj) n := by
  rw [rankAppendForm j n,←appendAssoc,rankZeroTail,rankZeroTail,appendCopiesSelf,addComm,
    rankAppendForm (m⊕ₚj) n,rankZeroTail]

theorem rankOne (m:M):appendM (rank m Z) (consN oneOrd Z)=rank (S m) Z := by
  have e:rank (S Z) Z=consN oneOrd Z:=by rw [rankSucc,rankZeroTail,copiesZero]
  rw [←e,rankAppendOmega,addS,addZ]

theorem rankFiniteSucc (m n:M):appendM (rank m n) oneOrd=rank m (S n) := by
  have e:rank Z (S Z)=oneOrd:=by rw [rankZero,copiesSucc,copiesZero]
  rw [←e,rankAppendFinite,addS,addZ]

theorem rankHead (m n:M)(h:rank m n≠Z):F (P (rank m n))=Z∨F (P (rank m n))=oneOrd := by
  rcases casesZS m with z|⟨u,e⟩
  · rw [z,rankZero] at h ⊢
    rcases casesZS n with z|⟨u,e⟩
    · rw [z,copiesZero] at h; contradiction
    · rw [e,copiesSucc,consN,predS,fstPair];exact .inl rfl
  · rw [e,rankSucc,consN,predS,fstPair];exact .inr rfl

theorem rankValid (m n:M):validM (rank m n)=O := by
  apply Model.induction (fun m=>validM (rank m n)=O)
    (by unfold rank; pra_matrix)
  · rw [rankZero]
    exact ((domainCheckIff _ _).mp (copiesDomain (Z:M) Z n (zeroDomain _))).1
  · intro j ih
    rw [rankSucc,validCons,oneOrdinalValid,ih]
    by_cases h:rank j n=Z
    · simp [h,show (O:M)≠Z from Equations.nz _]
    · rcases rankHead j n h with z|z
      · simp [h,z,lessZeroRight,show (O:M)≠Z from Equations.nz _]
      · simp [h,z,lessIrreflexive,show (O:M)≠Z from Equations.nz _]

#print axioms rankValid
#print axioms rankAppendFinite
#print axioms rankAppendOmega
end Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
