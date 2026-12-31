import ArithmeticCodingMathlib.PrimrecBridge
import Mathlib.Computability.RE
import Mathlib.Computability.PartrecCode
import OrdinalAnalysisExamples.Comparison

/-! Every actual Mathlib recursively enumerable set admits a first-hit
primitive-recursive stage predicate, with a literal repository PR code.
The first-hit requirement matters: arbitrary monotone hit tests would
give infinite private-work branches in the comparison example. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.RelativeSearch
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Aperture Bridge Aperture.ComputabilityBridge

def hitBy (c : Code) (n t : Nat) : Bool := (evaln t c n).isSome
def firstHit (c : Code) (n t : Nat) : Bool :=
  hitBy c n t && (t == 0 || !(hitBy c n (t-1)))

theorem hitByPrim (c : Code) : Primrec₂ (hitBy c) := by
  exact Primrec.option_isSome.comp (primrec_evaln.comp
    ((Primrec.snd.pair (Primrec.const c)).pair Primrec.fst))

theorem hitByMono (c : Code) (n i j : Nat) (le : i ≤ j)
    (h : hitBy c n i = true) : hitBy c n j = true := by
  unfold hitBy at h ⊢
  cases ei : evaln i c n with
  | none => simp [ei] at h
  | some v =>
    have hit : v ∈ evaln i c n := by simp [ei]
    have h2 := evaln_mono le hit
    cases ej : evaln j c n <;> simp_all

theorem hitByComplete (c : Code) (n : Nat) :
    (∃ t, hitBy c n t = true) ↔ (eval c n).Dom := by
  rw [Part.dom_iff_mem]
  constructor
  · rintro ⟨t,h⟩
    unfold hitBy at h
    cases et : evaln t c n with
    | none => simp [et] at h
    | some v => exact ⟨v,evaln_sound (k := t) (by simp [et])⟩
  · rintro ⟨v,h⟩
    obtain ⟨t,ht⟩ := evaln_complete.mp h
    exact ⟨t,by unfold hitBy; rw [show evaln t c n = some v from ht]; rfl⟩

theorem firstHitIff (c : Code) (n t : Nat) :
    firstHit c n t = true ↔ hitBy c n t = true ∧ ∀ i < t, hitBy c n i = false := by
  simp only [firstHit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hit,z|last⟩
    · subst t; exact ⟨hit,fun i hi => by omega⟩
    · refine ⟨hit,fun i hi => ?_⟩
      cases h : hitBy c n i
      · rfl
      · have bad := hitByMono c n i (t-1) (by omega) h
        rw [bad] at last; contradiction
  · rintro ⟨hit,h⟩
    refine ⟨hit,?_⟩
    by_cases z : t = 0
    · exact Or.inl z
    · exact Or.inr (by rw [h (t-1) (by omega)]; rfl)

theorem firstHitUnique (c : Code) {n i j : Nat}
    (a : firstHit c n i = true) (b : firstHit c n j = true) : i = j := by
  obtain ⟨a,ha⟩ := (firstHitIff c n i).mp a
  obtain ⟨b,hb⟩ := (firstHitIff c n j).mp b
  rcases Nat.lt_trichotomy i j with h|h|h
  · rw [hb i h] at a; contradiction
  · exact h
  · rw [ha j h] at b; contradiction

theorem firstHitComplete (c : Code) (n : Nat) :
    (∃ t, firstHit c n t = true) ↔ (eval c n).Dom := by
  rw [← hitByComplete]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,((firstHitIff c n t).mp h).1⟩
  · intro h
    classical
    refine ⟨Nat.find h,(firstHitIff c n _).mpr ⟨Nat.find_spec h,?_⟩⟩
    intro t lt
    cases e : hitBy c n t
    · rfl
    · exact False.elim (Nat.find_min h lt e)

theorem firstHitPrim (c : Code) : Primrec₂ (firstHit c) := by
  unfold Primrec₂ firstHit
  exact Primrec.and.comp (hitByPrim c)
    (Primrec.or.comp (Primrec.beq.comp Primrec.snd (Primrec.const 0))
      (Primrec.not.comp ((hitByPrim c).comp Primrec.fst (Primrec.pred.comp Primrec.snd))))

/-- Quantifies over all recursively enumerable sets in the standard library. -/
theorem enumerableFirstHit {C : Nat → Prop} (re : REPred C) :
    ∃ h : Hit, Primrec₂ h ∧
      (∀ n, C n ↔ ∃ t, h n t = true) ∧
      (∀ n i j, h n i = true → h n j = true → i = j) ∧
      ∃ code : PR 2, ∀ n t, test code n t = (bif h n t then 1 else 0) := by
  have f : Partrec (fun n => (Part.assert (C n) fun _ => Part.some 0) : Nat →. Nat) := by
    exact (re.map (Computable.const 0).to₂).of_eq fun n => by
      simp [Part.ext_iff,eq_comm]
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp f)
  refine ⟨firstHit c,firstHitPrim c,?_,fun _ _ _ => firstHitUnique c,?_⟩
  · intro n; rw [firstHitComplete,hc]; simp [Part.assert]
  · have hnum : Primrec₂ (fun n t => bif firstHit c n t then 1 else 0) :=
      Primrec.cond (firstHitPrim c) (Primrec.const 1) (Primrec.const 0)
    obtain ⟨p,hp⟩ := literalPR₂ hnum
    exact ⟨p,hp⟩

#print axioms enumerableFirstHit
end OrdinalProperties.RelativeSearch
