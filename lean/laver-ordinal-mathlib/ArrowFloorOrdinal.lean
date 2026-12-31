import GradedClocks.ArrowFloor.Scripts
import TreeOrdinalInterpretation
import Mathlib.SetTheory.Ordinal.Veblen

/-! Exact scalar rank computation of the actual suspended Fan scripts.
Their physical prompt and full ranks therefore have ε₀ as a lower
bound, independently of any upper analysis. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Graded.ArrowFloor
open NativeQuery.TreeOrdinalInterpretation Ordinal Aperture.Tree
open scoped Ordinal
noncomputable section

def Rep : (i : Nat)→Denote (AType i)→Ordinal.{0}→Prop
  | 0,v,a=>rank (v .leaf)=a
  | 1,v,a=>∀ x b,Rep 0 x b→Rep 0 (v x) (b+a)
  | i+2,v,r=>∀ x a,0<a→Rep (i+1) x a→Rep (i+1) (v x) (a*ω^r)

theorem pointwiseRep (i : Nat) (f : Nat→Denote (AType i)) (r : Nat→Ordinal.{0})
    (mono : StrictMono r) (h : ∀ n,Rep i (f n) (r n)) :
    Rep i (pointwise (AType i) f) (⨆ n,r n) := by
  induction i generalizing r with
  | zero=>
    change (⨆ n,rank (f n .leaf)+1) = ⨆ n,r n
    have e (n : Nat) : rank (f n .leaf)=r n:=h n
    simp only [e]
    exact Ordinal.iSup_add_one mono
  | succ i ih =>
    cases i with
    | zero=>
      intro x b hx
      change Rep 0 (pointwise (AType 0) (fun n=>f n x)) (b+⨆ n,r n)
      rw [Ordinal.add_iSup]
      exact ih (fun n=>f n x) (fun n=>b+r n)
        ((isNormal_add_right b).strictMono.comp mono) (fun n=>h n x b hx)
    | succ i=>
      intro x b hb hx
      change Rep (i+1) (pointwise (AType (i+1)) (fun n=>f n x)) (b*ω^(⨆ n,r n))
      rw [(isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small,Ordinal.mul_iSup]
      exact ih (fun n=>f n x) (fun n=>b*ω^r n)
        ((isNormal_mul_right hb).strictMono.comp ((isNormal_opow one_lt_omega0).strictMono.comp mono))
        (fun n=>h n x b hb hx)

theorem iterateEq {α : Type} (f : α→α) (n : Nat) (x : α) :
    iterate f n x=f^[n] x := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>rw [iterate,ih,Function.iterate_succ_apply]

theorem iterateRight {α : Type} (f : α→α) (n : Nat) (x : α) :
    iterate f (n+1) x=f (iterate f n x) := by
  rw [iterateEq,Function.iterate_succ_apply',iterateEq]

theorem iterateRepZero (f : Denote (AType 1)) (b : Ordinal.{0}) (hf : Rep 1 f b)
    (x : Denote (AType 0)) (a : Ordinal.{0}) (hx : Rep 0 x a) (n : Nat) :
    Rep 0 (iterate f n x) (a+b*n) := by
  induction n with
  | zero=>simpa [iterate] using hx
  | succ n ih =>
    rw [iterateRight,Nat.cast_add_one,mul_add,mul_one,←add_assoc]
    exact hf _ _ ih

theorem iterateRepHigher (i : Nat) (f : Denote (AType (i+2))) (b : Ordinal.{0})
    (hf : Rep (i+2) f b) (x : Denote (AType (i+1))) (a : Ordinal.{0}) (ha : 0<a)
    (hx : Rep (i+1) x a) (n : Nat) :
    Rep (i+1) (iterate f n x) (a*ω^(b*n)) := by
  induction n with
  | zero=>simpa [iterate] using hx
  | succ n ih=>
    rw [iterateRight,Nat.cast_add_one,mul_add,mul_one,Ordinal.opow_add,←mul_assoc]
    exact hf _ _ (mul_pos ha (Ordinal.opow_pos _ omega0_pos)) ih

theorem castStrict : StrictMono (fun n : Nat=>(n : Ordinal.{0})) := by
  intro n m h
  change (n : Ordinal.{0}) < (m : Ordinal.{0})
  exact_mod_cast h

theorem ladderRep (i : Nat) : Rep (i+2) (ladderSem i) 1 := by
  intro f b hb hf
  rw [Ordinal.opow_one]
  cases i with
  | zero=>
    intro x a hx
    change Rep 0 (pointwise (AType 0) (fun n=>iterate f n x)) (a+b*ω)
    rw [←Ordinal.iSup_mul_natCast,Ordinal.add_iSup]
    exact pointwiseRep 0 _ _
      ((isNormal_add_right a).strictMono.comp ((isNormal_mul_right hb).strictMono.comp castStrict))
      (fun n=>iterateRepZero f b hf x a hx n)
  | succ i=>
    intro x a ha hx
    change Rep (i+1) (pointwise (AType (i+1)) (fun n=>iterate f n x)) (a*ω^(b*ω))
    rw [←Ordinal.iSup_mul_natCast,(isNormal_opow one_lt_omega0).leftOrdContinuous.map_ciSup bddAbove_of_small,Ordinal.mul_iSup]
    exact pointwiseRep (i+1) _ _
      ((isNormal_mul_right ha).strictMono.comp ((isNormal_opow one_lt_omega0).strictMono.comp
        ((isNormal_mul_right hb).strictMono.comp castStrict)))
      (fun n=>iterateRepHigher i f b hf x a ha hx n)

theorem tickRep : Rep 1 tickSem 1 := by
  intro x a hx
  change (⨆ _ : Nat,rank (x .leaf)+1)=a+1
  have e : rank (x .leaf)=a:=hx
  simp [e]

theorem zeroRep : Rep 0 (fun _=>.leaf) 0 := rfl

def towerFrom : Nat→Ordinal.{0}→Ordinal.{0}
  | 0,a=>a
  | n+1,a=>towerFrom n (ω^a)

theorem applyLadderRep (m : Nat) (f : Denote (AType (m+2))) (r : Ordinal.{0})
    (h : Rep (m+2) f r) :
    Rep 1 (applyLadderSem m f) (towerFrom (m+1) r) := by
  induction m generalizing r with
  | zero=>
    have e := h tickSem 1 zero_lt_one tickRep
    simpa [applyLadderSem,towerFrom] using e
  | succ m ih=>
    have t := h (ladderSem m) 1 zero_lt_one (ladderRep m)
    have hr : Rep (m+2) (f (ladderSem m)) (ω^r) := by simpa using t
    exact ih _ _ hr

theorem scriptRank (m : Nat) :
    rank ((script m).eval ())=towerFrom (m+1) 1 := by
  rw [scriptEval]
  have h := applyLadderRep m (ladderSem m) 1 (ladderRep m)
  have e := h (fun _=>.leaf) 0 zeroRep
  change rank (applyLadderSem m (ladderSem m) (fun _=>.leaf) .leaf)=0+towerFrom (m+1) 1 at e
  simpa using e

theorem towerEq (n : Nat) (a : Ordinal.{0}) :
    towerFrom n a=(fun o : Ordinal=>ω^o)^[n] a := by
  induction n generalizing a with
  | zero=>rfl
  | succ n ih=>rw [towerFrom,ih,Function.iterate_succ_apply]

theorem towerCofinal : (⨆ m : Nat,towerFrom (m+1) 1)=ε₀ := by
  have e (m : Nat) : towerFrom (m+1) 1=(fun o : Ordinal=>ω^o)^[m+2] 0 := by
    rw [towerEq,show m+2=(m+1)+1 from rfl,Function.iterate_succ_apply]
    simp
  simp only [e]
  apply le_antisymm
  · exact Ordinal.iSup_le (fun n=>(iterate_omega0_opow_lt_epsilon_zero _).le)
  · by_contra! h
    obtain ⟨n,hn⟩:=lt_epsilon_zero.mp h
    have lt : (fun o : Ordinal=>ω^o)^[n] 0 ≤ (fun o : Ordinal=>ω^o)^[n+2] 0 := by
      apply Monotone.monotone_iterate_of_le_map (isNormal_opow one_lt_omega0).strictMono.monotone
      · simp
      · omega
    exact (not_lt_of_ge (le_trans lt (Ordinal.le_iSup _ n))) hn

theorem physicalFloorLower (full : Bool) :
    ε₀≤⨆ d : Nat,rank (cap d full) := by
  rw [←towerCofinal]
  apply Ordinal.iSup_le
  intro m
  have h := mono (scriptLower (script m) (script m).budget (Nat.le_refl _) full)
  rw [scriptRank] at h
  exact le_trans h (Ordinal.le_iSup _ (script m).budget)

theorem historyFloorLower :
    ε₀≤⨆ d : Nat,Ordinal.type (historyOrder d).lt := by
  apply le_trans (physicalFloorLower true)
  apply Ordinal.iSup_le
  intro d
  have sub := Aperture.Descent.compareRanks (historyOrder d)
    (Aperture.Bridge.labelBound (Aperture.KB.labels (cap d true)))
    (Aperture.Descent.checkCovers (historyOrder d) (Aperture.KB.label []))
  have b := mono (Tree.trans sub (child _ _))
  change rank (cap d true) ≤ rank (Aperture.Descent.descent (historyOrder d)) at b
  rw [descentRank] at b
  exact le_trans b (Ordinal.le_iSup _ d)

#print axioms pointwiseRep
#print axioms ladderRep
#print axioms scriptRank
#print axioms physicalFloorLower
#print axioms historyFloorLower
end
end Aperture.Graded.ArrowFloor
