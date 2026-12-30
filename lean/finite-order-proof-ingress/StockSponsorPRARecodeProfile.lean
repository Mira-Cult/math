import StockSponsorPRARecodeTypedTerm

/-!
**Search terms** · quantifier-free depth test | well-formed formula profile | binder and binary inversion
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair constant eqIf)
open Aperture.PRA
open Aperture.PRA.Finite
open Aperture.PRA.Finite.Printer (nodeN)
open StockModelSourceGrammar (Parsed)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

open StockIndexedSourcePRWell (wfPR depthTest)
open StockModelOrderedCat (size)
open Delayed.Roster (bumped bump_size)
open Delayed.Covariance (coord tagged width need gate join way tmcoord bin_coord neg_coord bind_coord
  bin_tag bind_tag depth_next double_ne input_depth coord_rec)
attribute [local instance] Classical.propDecidable

/-- Keep every coordinate tested by the source checker, including the unused
sorts above the actual width of the subformula. -/
theorem checks (f c : M) : at2 wfPR f c = O ↔
    tagged f ∧ width f ≤ₚ size c ∧ ∀ i, i <ₚ size c → need f i ≤ₚ valAtM i c := by
  have eq : at2 wfPR f c =
      cond (coord f Z) Z (cond (width f ⊖ₚ size c) (at3 depthTest (size c) f c) Z) := by
    unfold at2 wfPR
    simp only [chooseE,twoE,Equations.proj,Equations.zero,Aperture.PRA.subE,incE,oneE,threeE]
    rfl
  rw [eq,tagged,LEq]
  by_cases e : coord f Z = Z
  · rw [e,condZ]; simp [Ne.symm oneNeZero]
  rw [condNZ e,and_iff_right e]
  by_cases h : width f ⊖ₚ size c = Z
  · rw [h,condZ,and_iff_right rfl]
    exact Delayed.initialSegment (fun i => need f i ≤ₚ valAtM i c)
      (fun j => at3 depthTest j f c = O) (by pra_matrix)
      (by unfold at3 depthTest; rw [Equations.recZ,incE,Equations.zero];rfl)
      (fun j => depth_next j f c) _
  rw [condNZ h]
  simp [h,Ne.symm oneNeZero]

theorem negCheck {f c : M} (h : at2 wfPR (node1M 3 f) c = O) : at2 wfPR f c = O := by
  simpa only [checks,tagged,width,need,neg_coord] using h

theorem binCheck {j : Nat} {a b c : M} (e : j = 4 ∨ j = 5 ∨ j = 6)
    (h : at2 wfPR (node2M j a b) c = O) : at2 wfPR a c = O ∧ at2 wfPR b c = O := by
  obtain ⟨t,w,d⟩ := (checks _ _).mp h
  rw [width,bin_coord _ _ _ _ e,join,condNZ oneNeZero,maxM_le_iff] at w
  simp only [need,bin_coord _ _ _ _ e,join,condS,maxM_le_iff] at d
  have tt := bin_tag e t
  rw [checks,checks]
  exact ⟨⟨tt.1,w.1,fun i hi => (d i hi).1⟩,tt.2,w.2,fun i hi => (d i hi).2⟩

theorem bindCheck {j : Nat} {s a c : M} (e : j = 7 ∨ j = 8)
    (h : at2 wfPR (node2M j s a) c = O) :
    s <ₚ size c ∧ at2 wfPR a (bumped c s) = O := by
  obtain ⟨t,w,d⟩ := (checks _ _).mp h
  rw [width,bind_coord _ _ _ _ e,gate,condNZ oneNeZero,ite_eq_left rfl,maxM_le_iff] at w
  rw [checks,bump_size]
  refine ⟨w.1,bind_tag e t,w.2,?_⟩
  intro i hi
  have h := d i hi
  rw [need,bind_coord _ _ _ _ e,gate,condS,ite_eq_right (double_ne _)] at h
  by_cases eq : s = i
  · subst i
    rw [ite_eq_left rfl] at h
    rw [hit _ _ w.1,need]
    rcases Checker.peel (coord a (S (S s))) with z|⟨k,eq⟩
    · rw [z]; exact leZ _
    rw [eq,predS] at h
    rw [eq]; exact leSucc h
  · rw [ite_eq_right (fun he => eq (Equations.inj _ _ (Equations.inj _ _ he)).symm)] at h
    rw [miss _ _ _ w.1 eq]
    exact h

#print axioms checks
#print axioms binCheck
#print axioms bindCheck
end StockSponsor.PRA.Recode
