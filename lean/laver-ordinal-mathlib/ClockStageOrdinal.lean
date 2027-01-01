import ClockEarlyOrdinal
import Mathlib.SetTheory.Ordinal.Exponential
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace NativeQuery.ClockEarlyOrdinal
open Aperture.Graded Aperture.Graded.RoleContext Aperture.Graded.RoleContext.PrivateFrames
open Ordinal
noncomputable section

def Budget (b p : Ordinal.{0}) (n : Nat) : Ordinal.{0} :=
 b+p*(↑(2*n+2) : Ordinal.{0})

theorem budgetBase {b p : Ordinal.{0}} {n : Nat} (hp : 1≤p) :
 b+1≤Budget b p n := by
 unfold Budget
 apply add_le_add_right
 exact hp.trans (by
   have hm : (1:Ordinal.{0})≤↑(2*n+2) := by exact_mod_cast (show 1≤2*n+2 by omega)
   simpa only [mul_one] using mul_le_mul_right hm p)

theorem budgetStep {b p : Ordinal.{0}} {m n : Nat} (hp : 1≤p) (hm : m<n) :
 Budget (b+p) p m+1≤Budget b p n := by
 unfold Budget
 calc
   (b+p)+p*(↑(2*m+2):Ordinal.{0})+1 ≤ (b+p)+p*(↑(2*m+2):Ordinal.{0})+p :=
      add_le_add_right hp _
   _ = b+p*(↑(2*m+4):Ordinal.{0}) := by
      have e : (↑(2*m+4) : Ordinal.{0})=1+(↑(2*m+2):Ordinal.{0})+1 := by
        exact_mod_cast (show 2*m+4=1+(2*m+2)+1 by omega)
      rw [e]
      simp only [mul_add,mul_one,add_assoc]
   _ ≤ b+p*(↑(2*n+2):Ordinal.{0}) :=
      add_le_add_right (mul_le_mul_right (by exact_mod_cast (show 2*m+4≤2*n+2 by omega)) p) b

def BirthCharge (p : Ordinal.{0}) (x : V) (u : List I) : Prop :=
 ∀ f j, Birth x u f j → GateReady f → Early.Stops (clock 0 4) (FiniteHeight.askScene f) →
   ∀ b : Ordinal.{0}, Stock (fun g=>gateRank g≤b) f → gateRank f≤b+p

theorem stageRank {x : V} {u : List I} {b p : Ordinal.{0}} {n : Nat}
 (hp : 1≤p) (hu : LocalList u) (hg : StateGood (.run x (u++[.observe])))
 (hs : Early.Stops (clock 0 4) (.run x (u++[.observe])))
 (hN : FiniteHeight.Bound n (.run x (u++[.observe])))
 (hstock : StateStock (fun f=>gateRank f≤b) (.run x (u++[.observe])))
 (hc : BirthCharge p x u) :
 eRank (.run x (u++[.observe]))≤Budget b p n := by
 cases u with
 | nil => exact (observeRank hstock.1 hs).trans (budgetBase hp)
 | cons o u =>
   have ho := hu.1
   have htail := hu.2
   have hmono : ∀ f, gateRank f≤b → gateRank f≤b+p := fun f hf=>hf.trans le_self_add
   have hstock' := stateMono hmono _ hstock
   have hd : DotStock (fun f=>gateRank f≤b+p) x o := by
     intro he
     subst o
     exact hc x 0 (.here x u) (dotArgumentReady hg) (jumpStop hs) b hstock.1
   change eRank (.run x (o::(u++[.observe])))≤Budget b p n
   change Early.Stops (clock 0 4) (.run x (o::(u++[.observe]))) at hs
   change FiniteHeight.Bound n (.run x (o::(u++[.observe]))) at hN
   have hr : eRank (.run x (o::(u++[.observe])))=⨆ a : Nat, eRank (Early.step (clock 0 4) x (u++[.observe]) a o)+1 := eRankNext hs
   rw [hr]
   apply Ordinal.iSup_le
   intro a
   obtain ⟨m,hm,hN'⟩:=FiniteHeight.Bound.next hN a (FiniteHeight.smallLocal ho a)
   have hs' := stopNext hs a
   change StateGood (.run x (o::(u++[.observe]))) at hg
   change StateStock (fun f=>gateRank f≤b+p) (.run x (o::(u++[.observe]))) at hstock'
   have hg' := earlyStepGood x (u++[.observe]) o a hg
   have hst' := earlyStepStock hstock' hd a
   -- The shortcut branch is a direct observation of the freshly born payload.
   by_cases hj : o=.call .dot ∧ a≠0
   · obtain ⟨rfl,ha⟩:=hj
     have he := earlyJump x (u++[.observe]) a ha
     rw [he] at hs' hst' ⊢
     exact (add_le_add ((observeRank hst'.1 hs').trans (budgetBase (b:=b+p) (n:=m) hp)) le_rfl).trans (budgetStep hp hm)
   · have hj' : o≠.call .dot ∨ a=0 := by
       by_cases he:o=.call .dot
       · exact .inr (Classical.byContradiction fun ha=>hj ⟨he,ha⟩)
       · exact .inl he
     have he := earlyAgrees (x:=x) (k:=u++[.observe]) a hj'
     rw [he] at hs' hg' hst' hN' ⊢
     have he' := stepAppend (clock 0 4) x [] (u++[.observe]) a o ho
     simp only [List.nil_append] at he'
     cases e:step (clock 0 4) x [] a o with
     | blocked =>
       rw [e] at he'
       rw [he']; change eRank .blocked+1≤Budget b p n; rw [eRankBlocked]
       exact (add_le_add (zero_le : (0:Ordinal.{0})≤Budget (b+p) p m) le_rfl).trans (budgetStep hp hm)
     | run y v =>
       rw [e] at he'
       simp only [extend] at he'
       rw [he'] at hs' hg' hst' hN' ⊢
       have hl := localAppend (localOutput a ho e) htail
       have hc' : BirthCharge p y (v++u) := by
         intro f j hb hfr hfs c hst
         exact hc f (j+1) (.next a ho e hb) hfr hfs c hst
       have hh := stageRank (n:=m) hp hl
         (by simpa [List.append_assoc] using hg')
         (by simpa [List.append_assoc] using hs')
         (by simpa [List.append_assoc] using hN')
         (by simpa [List.append_assoc] using hst') hc'
       have hh' : eRank (.run y (v++(u++[.observe])))≤Budget (b+p) p m := by
         simpa [List.append_assoc] using hh
       exact (add_le_add hh' le_rfl).trans (budgetStep hp hm)
 termination_by n
 decreasing_by omega

#print axioms stageRank
end
end NativeQuery.ClockEarlyOrdinal
