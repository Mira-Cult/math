import Z2Reply97Aux
import Z2Reply97DonorBinding

namespace Z2Reply97Detour
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Reply97Local Z2Reply97Ownership
open Z2Reply97DonorBinding Z2Reply97Normal

theorem detourFirst {t : Int→Nat} {h : Int} {n : Nat} {out : Z2Reply97Ownership.Lane}
    (data : t h=1 ∨ t h=2) (pos : 0<n) (g : Bound (cut 23 h t) n out) :
    Bound (cut 42 h t) n out := by
  have one : tagged.advance (cut 42 h t) 1=tagged.advance (cut 23 h t) 1 := by
    change (laneStep (cut 42 h t)).1=(laneStep (cut 23 h t)).1
    rcases data with x|x
    · have r : imageTape t h=1 := by simp [imageTape,x,Z2Prelude94Chart.ink]
      simp [laneStep,cut,C,step,applyArm,r,Z2Reply97Local.ReplyMode.advance,
        show raw94 42 1=some ⟨7,.right,.work 37,none⟩ by decide,
        show raw94 23 1=some ⟨7,.right,.work 37,none⟩ by decide]; rfl
    · have r : imageTape t h=2 := by simp [imageTape,x,Z2Prelude94Chart.ink]
      simp [laneStep,cut,C,step,applyArm,r,Z2Reply97Local.ReplyMode.advance,
        show raw94 42 2=some ⟨23,.right,.work 28,none⟩ by decide,
        show raw94 23 2=some ⟨23,.right,.work 28,none⟩ by decide]; rfl
  have follow (k : Nat) (hk : 0<k) : tagged.advance (cut 42 h t) k=tagged.advance (cut 23 h t) k := by
    rw [show k=1+(k-1) by omega,tagged.advance_add,tagged.advance_add,one]
  refine ⟨(follow n pos).trans g.1,?_⟩
  intro i hi
  by_cases z : i=0
  · subst i
    rcases data with x|x <;> simp [WordEventSystem.advance,owned,cut,C,imageTape,x,
      Z2Prelude94Chart.ink,Z2Reply97Local.ReplyMode.owns]
  · rw [follow i (by omega)]
    exact g.2 i hi

theorem enterDetour {t : Int→Nat} {h : Int} (loan : t h=27) :
    Bound (cut 1 h t) 1 (cut 42 (h+1) (patch t h 6)) := by
  unfold cut
  rw [imagePatch]
  exact Bound.one (m:=.ordinary) (q:=1) (a:=7) (h:=h)
    (show imageTape t h=7 by simp [imageTape,loan,Z2Prelude94Chart.ink])
    (show raw94 1 7=some ⟨6,.right,.work 42,none⟩ by decide) (by decide)


theorem publishToDetour (t : Int→Nat) (p c : Int)
    (ord : p<c) (atLast : t c=1) (atPivot : t p=27)
    (span : ∀ x, p<x → x<c → t x=1 ∨ t x=2 ∨ t x=3 ∨ t x=31) :
    Bound (cut 6 c t) (1+(c-p).toNat) (cut 42 (p+1) (patch (patch t c 5) p 6)) := by
  let u := patch t c 5
  have first := kick (h':=c-1) atLast
      (show raw 6 1=some ⟨5,.left,.work 1,none⟩ by decide) rfl
  have mid := scanLeft 1 (c-1) p u (by omega) (by
    intro x lo hi
    have eq : u x=t x := by simp [u,patch,show x≠c by omega]
    rw [eq]
    rcases span x lo (by omega) with a|a|a|a <;> rw [a] <;> decide)
  have ru : u p=27 := by simp [u,patch,show p≠c by omega,atPivot]
  have tail := enterDetour ru
  have a : Bound (cut 6 c t) 1 (cut 1 (c-1) u) := first.1
  have b : Bound (cut 1 (c-1) u) (c-1-p).toNat (cut 1 p u) := mid.1
  have z := (a.comp b).comp tail
  simpa [u,show 1+(c-1-p).toNat+1=1+(c-p).toNat by omega] using z
end Z2Reply97Detour
#print axioms Z2Reply97Detour.detourFirst
#print axioms Z2Reply97Detour.publishToDetour
