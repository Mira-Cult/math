import OrdinalAnalysisAdaptersTransfer436.BoundedPositions
import OrdinalAnalysis.StaticVerifier
import OrdinalAnalysisAdaptersPA436.ProofTheory
import OrdinalAnalysisAdaptersPA436.Certificates

/-!
# Least uniform cut-free height bounds for PA judgments
Search terms · PA cut elimination | least height | arithmetic certificate |
strict nonattainment | epsilon zero | ordinal bound

A certificate and its proposed conclusion are checked together. We measure
the least height parameter in the published uniform cut-free conclusion
for that formula. The initial numerical threshold may vary with the bound.
This is a property of the conclusion. It measures neither the physical
length of a run nor the height of a particular reduction of the input tree.
The static verifier has one host step and no queries or edits.
-/
set_option autoImplicit false
namespace OrdinalAnalysis.Positions.PAHeights
open Bounded PALogic.Spec.PA OrdinalAnalysisAdaptersPA436
open BeeperPA.Ordinal (E0 RawE0)
open scoped Ordinal

abbrev Input := Certificate × Form

def accepted (p : Input) := Certificates.calculus.accepts p.1 p.2
def check (p : Input) := Certificates.calculus.checks p.1 p.2

theorem check_iff (p : Input) : check p = true ↔ accepted p :=
  Certificate.check_exact _ _

def verifier := StaticVerifier.verifier accepted check check_iff Prod.snd
  ⟨(.eqRefl .zero, .eq .zero .zero), (check_iff _).mp rfl⟩
  (fun p => accepted p ∧ p.2 = Form.bot)

theorem admission : Capability.Derivation.SourceAdmissionExact verifier check := check_iff

noncomputable section
abbrev Level := Value .cnf
def read (a : Level) : Ordinal.{0} := (Ordinal.ToType.mk.symm a).val

/-- Candidate bounds range over *all* ordinals, including ε₀ and above.
Each witness uses one threshold d.2 ≥ 2 and the same d.1 for every
parameter above the threshold and every corresponding bounded valuation. -/
def sufficient (f : Form) : Set Ordinal.{0} :=
  {x | ∃ d : E0 × Nat, cutFreeResult f d ∧ d.1.val.value ≤ x}

def attains (a : Level) (p : Input) :=
  accepted p ∧ IsLeast (sufficient p.2) (read a)

def calibration := target .cnf (S := StaticVerifier.sig Input Form) attains

theorem small {p : Input} (h : accepted p) :
    ∃ x ∈ sufficient p.2, x < ε₀ := by
  obtain ⟨d,hd⟩ := paCutFreeExistence.sound p.2 (Certificates.derivationSound _ _ h)
  exact ⟨d.1.val.value,⟨d,hd,le_rfl⟩,RawE0.value_lt_epsilon _⟩

theorem functional {a b : Level} {p : Input} (ha : calibration.attainedBy a p)
    (hb : calibration.attainedBy b p) : a = b :=
  Ordinal.ToType.mk.symm.injective (Subtype.ext (ha.2.unique hb.2))

theorem exactDomain (p : Input) : verifier.source p ↔ ∃! a, calibration.attainedBy a p := by
  constructor
  · intro h
    obtain ⟨x,hx,hlt⟩ := small h
    obtain ⟨y,hy,hmin⟩ := wellFounded_lt.has_min (sufficient p.2) ⟨x,hx⟩
    have least : IsLeast (sufficient p.2) y := ⟨hy,fun z hz => le_of_not_gt (hmin z hz)⟩
    let a := point .cnf y ((least.2 hx).trans hlt.le)
    have ha : calibration.attainedBy a p := by
      refine ⟨h,?_⟩
      simpa only [a,read,point,OrderIso.symm_apply_apply] using least
    exact ⟨a,ha,fun _ hb => functional hb ha⟩
  · rintro ⟨a,ha,_⟩
    exact ha.1

/-- The minimum is realized by a witness of the original cut-free
relation. It is not just an infimum of bounds. -/
theorem minimum {p : Input} {a : Level} (ha : calibration.attainedBy a p) :
    ∃ d : E0 × Nat, cutFreeResult p.2 d ∧ d.1.val.value = read a ∧
      ∀ e, cutFreeResult p.2 e → d.1.val.value ≤ e.1.val.value := by
  obtain ⟨d,hd,hda⟩ := ha.2.1
  have e := le_antisymm hda (ha.2.2 ⟨d,hd,le_rfl⟩)
  exact ⟨d,hd,e,fun m hm => hda.trans (ha.2.2 ⟨m,hm,le_rfl⟩)⟩

theorem strict : Capability.Calibration.NoLargerAttainment verifier calibration := by
  intro a p h ha
  obtain ⟨x,hx,hlt⟩ := small h
  have htop : read (top .cnf) = ε₀ := by
    change read (point .cnf (bound .cnf) le_rfl) = bound .cnf
    simp only [read, point, OrderIso.symm_apply_apply]
  change a < top .cnf
  apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
  exact ((ha.2.2 hx).trans_lt hlt).trans_eq htop.symm

/-- All accepted proofs of the same conclusion give the same parameter.
In particular this assignment cannot detect redundant proof steps. -/
theorem sameConclusion {p q : Input} (hp : accepted p) (hq : accepted q)
    (e : p.2 = q.2) (a : Level) :
    calibration.attainedBy a p ↔ calibration.attainedBy a q :=
  ⟨fun h => ⟨hq,e ▸ h.2⟩,fun h => ⟨hp,e.symm ▸ h.2⟩⟩

/-- An independently provable conclusion cannot legitimize the wrong tree. -/
theorem mismatched :
    Derives (.eq (.succ .zero) (.succ .zero)) ∧
    ¬ ∃ a, calibration.attainedBy a (.eqRefl .zero,.eq (.succ .zero) (.succ .zero)) := by
  refine ⟨.eqRefl _,?_⟩
  rintro ⟨_,h⟩
  exact (by decide : check (.eqRefl .zero,.eq (.succ .zero) (.succ .zero)) ≠ true)
    ((check_iff _).mpr h.1)

end
end OrdinalAnalysis.Positions.PAHeights
