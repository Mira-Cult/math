import OrdinalAnalysisAdaptersTransfer436.BoundedPositions
import OrdinalAnalysis.StaticVerifier
import OrdinalAnalysisAdaptersBuchholzMathlib436.UFiniteBoundary
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.FixedCutTheorem

/-!
# Strict cofinality of certified finite Buchholz cuts
Search terms · Π¹₁-CA₀ | fresh stage | checked cut formula | benchmark |
cofinal attainment | strict nonattainment | finite-index union

An input pairs n with a certificate for the well-foundedness of the
numerical cut freshNotation (n+1), definitionally cutNotation (n+2) 1.
The measured ordinal is that order's actual type on its legal codes.
The operational target evaluates the published checker in a single
host step. There are no queries, edits or contradiction judgments.
The result concerns these certified cuts only. It gives neither a norm on
all proofs nor an executable compiler producing the certificates.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.Positions.CertifiedCuts
open Operational Bounded
open OrdinalAnalysisAdaptersBuchholzMathlib436 ClassicalBuchholz
open ParameterFreeReaders.ObjectID.Named
open L2Logic.ACA0 (Certificate)

abbrev Input := Nat × Certificate

def formula (n : Nat) := cutFormula (n+2) 1

theorem meaning (n : Nat) : Capability.Justification.FormulaMeaning fullTruth (formula n)
    (WellFoundedSpec (freshNotation (n+1)).order) :=
  cutActualMeaning (n+2) 1

def accepted (p : Input) := Certificate.Accepts L2Logic.Pi11CA0.Extra p.2 (formula p.1)

def check (p : Input) := Certificate.check L2Logic.Pi11CA0.extraCheck p.2 (formula p.1)

theorem check_iff (p : Input) : check p = true ↔ accepted p :=
  Certificate.checkExact L2Logic.Pi11CA0.extraExact _ _

/-- The outer set binder fixes the parameter even before inspecting the matrix.
A certificate cannot be attached to a different stage. -/
theorem stageUnique {m n : Nat} {c : Certificate} (hm : accepted (m,c)) (hn : accepted (n,c)) :
    m = n := by
  have e : formula m = formula n := hm.2.symm.trans hn.2
  have h : m+2+1 = n+2+1 := (L2Logic.L2.Form.all1.inj e).1
  omega

theorem certified (n : Nat) : ∃ c : Certificate, check (n,c) = true :=
  finiteCutPi11Certificate (n+2) 1 (by omega)

abbrev sig := StaticVerifier.sig Input L2Logic.L2.Form

def verifier : Target sig := StaticVerifier.verifier accepted check check_iff
    (fun p => formula p.1) (by
      obtain ⟨c,h⟩ := certified 0
      exact ⟨(0,c),(check_iff _).mp h⟩) (fun _ => False)

noncomputable section
local instance (n : Nat) : IsWellOrder (freshNotation (n+1)).order.Carrier
    (freshNotation (n+1)).order.lt := wo (freshEffective _).toWellOrderedNotation

def cutType (n : Nat) := Ordinal.type (freshNotation (n+1)).order.lt

theorem cutType_eq (n : Nat) : cutType n = benchmark (n+1) :=
  intervalType _ _ (freshNumericOrdinalIso (n+1) (Nat.succ_pos n))

theorem cutType_lt (n : Nat) : cutType n < unionBenchmark :=
  (cutType_eq n).trans_lt (UBoundary.benchmark_lt_union _ (Nat.succ_pos n))

theorem cutType_pos (n : Nat) : 0 < cutType n := by
  rw [cutType_eq]
  have h := fresh_value_lt (Nat.succ_pos n) ⟨.zero,trivial,.zero⟩
  simpa only [value] using h

abbrev Level := Value .union
def read (a : Level) := (Ordinal.ToType.mk.symm a).val

def attains (a : Level) (p : Input) := check p = true ∧ read a = cutType p.1

def calibration := target .union (S := sig) attains

theorem read_lt (a b : Level) : read a < read b ↔ a < b :=
  Ordinal.ToType.mk.symm.lt_iff_lt

theorem read_top : read (top .union) = unionBenchmark := by
  change read (point .union (bound .union) le_rfl) = bound .union
  simp [read, point]

def level (n : Nat) : Level := point .union (cutType n) (cutType_lt n).le

theorem read_level (n : Nat) : read (level n) = cutType n := by
  simp [read, level, point]

/-- This is exactly the checked syntax paired with its independent ψ value. -/
theorem attained_iff (a : Level) (p : Input) : calibration.attainedBy a p ↔
    verifier.source p ∧ read a = benchmark (p.1+1) := by
  rw [← cutType_eq]
  exact and_congr (check_iff p) Iff.rfl

theorem exact_domain (p : Input) : verifier.source p ↔ ∃! a, calibration.attainedBy a p := by
  rw [show verifier.source p ↔ check p = true from (check_iff _).symm]
  constructor
  · intro h
    refine ⟨level p.1,⟨h,read_level p.1⟩,fun a ha => ?_⟩
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext (ha.2.trans (read_level p.1).symm))
  · rintro ⟨_,h,_⟩
    exact h.1

/-- The value is determined by the proof tree itself, even if the stage
label in the input is allowed to vary. -/
theorem certificateFunctional {m n : Nat} {c : Certificate} {a b : Level}
    (ha : calibration.attainedBy a (m,c)) (hb : calibration.attainedBy b (n,c)) : a = b := by
  have e : m = n := stageUnique ((check_iff (m,c)).mp ha.1) ((check_iff (n,c)).mp hb.1)
  subst n
  exact Ordinal.ToType.mk.symm.injective (Subtype.ext (ha.2.trans hb.2.symm))

/-- Strict cofinality does not entail exact realization. Each positive
stage has a legal zero code, so its order type is positive. -/
theorem missesZero : ∃ a, read a = 0 ∧ a < top .union ∧ ∀ p, ¬ calibration.attainedBy a p := by
  have h : 0 < unionBenchmark := (cutType_pos 0).trans (cutType_lt 0)
  let a := point .union 0 h.le
  have e : read a = 0 := by simp [a, read, point]
  refine ⟨a,e,(read_lt _ _).mp ((e.trans_lt h).trans_eq read_top.symm),?_⟩
  intro p hp
  exact (cutType_pos p.1).ne (e.symm.trans hp.2)

theorem strict : Capability.Calibration.NoLargerAttainment verifier calibration := by
  intro a p _ h
  exact (read_lt _ _).mp ((h.2.trans_lt (cutType_lt p.1)).trans_eq read_top.symm)

theorem strictlyCofinal (a : Level) (ha : a < top .union) :
    ∃ n c, verifier.source (n,c) ∧ calibration.attainedBy (level n) (n,c) ∧ a < level n := by
  have h : read a < unionBenchmark := ((read_lt _ _).mpr ha).trans_eq read_top
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp h
  obtain ⟨c,hc⟩ := certified n
  exact ⟨n,c,(check_iff _).mp hc,⟨hc,read_level n⟩,
    (read_lt _ _).mp (hn.trans_eq ((read_level n).trans (cutType_eq n)).symm)⟩

theorem cofinal : Capability.Calibration.CofinalAttainment verifier calibration := by
  intro a ha
  obtain ⟨n,c,hs,h,hlt⟩ := strictlyCofinal a ha
  exact ⟨level n,(n,c),hs,h,.inr hlt⟩

def dictionary : ExactCalibration verifier Presentation.union.names.order calibration where
  toUpperCalibration := Bounded.upper .union (S := sig) attains
  excludesLarger := strict
  cofinal := cofinal

end
end OrdinalAnalysis.Positions.CertifiedCuts
