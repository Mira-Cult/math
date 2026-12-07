import Stair28.TwoProtectorCut

namespace Stair28.TwoProtectorFlights
open TMLib.Generic
open Geometry (LR)
open TwoProtectorReturn TwoProtectorRestart TwoProtectorCut
set_option autoImplicit false

theorem path6_of_exec {a b : C6} {word : List Bool}
    (out : target.advance word.length a = b)
    (ticks : ∀ i (hi : i < word.length),
      (target.step (target.advance i a)).2 = .executed word[i] false) :
    Path6 a word b := by
  induction word generalizing a with
  | nil => subst b; exact .done _
  | cons x xs ih =>
    let n := (target.step a).1
    have head : target.step a = (n,.executed x false) := by
      have t := ticks 0 (by simp)
      exact Prod.ext rfl t
    apply Path6.link head
    apply ih
    · exact out
    · intro i hi
      exact ticks (i+1) (by simpa using hi)

theorem paint_path (high : Bool) (D l r : List Ink) (h : Int) (ok : Data D) :
    Path6 (atR (newQ high) h l ((D.map paint6).reverse++r)) (off D.length)
      (atR (newQ high) (h+D.length) (D++l) r) := by
  have v := (return_corridor high D l [] r h ok).2
  apply path6_of_exec
  · rw [off_len]; exact v.1
  · intro i hi
    rw [off_get _ _ hi]
    exact v.2 i (by simpa using hi)

/-- Left scan over actual explicit owned cells, independent of what
the later lexical return will do. -/
theorem scanL6 (q : Q) (f : Ink → Ink) (D l r : List Ink) (h : Int)
    (arms : ∀ x ∈ D, trans6 q (shade x) = arm (shade (f x)) .left q) :
    Path6 (atL q h (D++l) r) (off D.length)
      (atL q (h-D.length) l ((D.map f).reverse++r)) := by
  induction D generalizing h r with
  | nil => simpa using Path6.done (atL q h l r)
  | cons x xs ih =>
    have rest := ih (f x::r) (h-1) (fun y hy => arms y (by simp [hy]))
    have step := Path6.then_L (w:=f x) (arms x (by simp)) rest
    have hh : h-1-(xs.length:Int)=h-((x::xs).length:Int) := by simp; omega
    simpa [hh,List.reverse_cons,List.append_assoc] using step

def payQ (x : Ink) : Q := if x=X then 3 else 4
def loan6 (x : Ink) : Ink := if x=X then B else P
def repaint (x : Ink) : Ink := paint6 (Salvage x)

theorem borrow6 {x : Ink} (hx : x = X ∨ x = P) :
    trans6 0 (shade x) = arm (shade (loan6 x)) .left (payQ x) := by
  rcases hx with rfl|rfl <;> rfl

theorem fly6 {x y : Ink} (hx : x = X ∨ x = P)
    (hy : y = X ∨ y = P ∨ (x = P ∧ y = O)) :
    trans6 (payQ x) (shade y) = arm (shade (repaint y)) .left (payQ x) := by
  rcases hx with rfl|rfl
  · rcases hy with rfl|rfl|bad
    · rfl
    · rfl
    · exact False.elim ((by decide : X ≠ P) bad.1)
  · rcases hy with rfl|rfl|⟨_,rfl⟩ <;> rfl

theorem loanEnd6 {x : Ink} (hx : x = X ∨ x = P) :
    trans6 5 (shade (loan6 x)) = arm (shade x) .left 0 := by
  rcases hx with rfl|rfl <;> rfl

/-- Ordinary return for actual low funded/unfunded, comparator pay,
or center commit. The row witness names the physical left stop. -/
theorem low6 (h : Int) (D bank r : List Ink) (x stop emitted : Ink)
    (hx : x = X ∨ x = P)
    (d : ∀ y ∈ D, y = X ∨ y = P ∨ (x = P ∧ y = O))
    (turn : trans6 (payQ x) (shade stop) = arm (shade emitted) .right 5) :
    Path6 (atR 0 h (D++stop::bank) (x::r)) (off (2*D.length+3))
      (atL 0 (h-1) (D.map Salvage++emitted::bank) (x::r)) := by
  let v := D.map Salvage
  let p : Int := h-1-(D.length:Int)
  have vd : Data v := salvage_data D (by
    intro y hy
    rcases d y hy with ha | hb | hc
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hc.2))
  have left := scanL6 (payQ x) repaint D (stop::bank) (loan6 x::r) (h-1)
    (fun y hy => fly6 hx (d y hy))
  rw [atLR] at left
  have mapped : D.map repaint = (D.map Salvage).map paint6 := by
    simp [List.map_map,repaint,Function.comp_def]
  rw [mapped] at left
  have left' : Path6 (atL (payQ x) (h-1) (D++stop::bank) (loan6 x::r)) (off D.length)
      (atR (payQ x) p bank (stop::(v.map paint6).reverse++loan6 x::r)) := by
    simpa only [p,v,List.cons_append] using left
  have back := paint_path false v (emitted::bank) (loan6 x::r) (p+1) vd
  have repay : Path6 (atR 5 (p+1+v.length) (v++emitted::bank) (loan6 x::r)) [false]
      (atL 0 (p+1+v.length-1) (v++emitted::bank) (x::r)) :=
    Path6.then_L (q:=5) (q':=0) (x:=loan6 x) (w:=x) (loanEnd6 hx) (.done _)
  have hh : p+1+(v.length:Int)-1=h-1 := by simp [p,v]; omega
  rw [hh] at repay
  have tail := back.append repay
  have turned := Path6.then_R (m:=false) turn tail
  have all := Path6.then_L (m:=false) (borrow6 hx) (left'.append turned)
  rw [show [false] = off 1 from rfl] at all
  simpa only [v,List.length_map,atLR,←off_succ,off_sum,
    show D.length+(D.length+1+1)+1=2*D.length+3 by omega] using all

/-- High test owns a real E on the left and B on the right. Both
rightward phases use the same target state, but B is repaid before
the first unpainted tested X may be visited. -/
theorem high6 (h : Int) (c : Nat) (D bank r : List Ink) (ok : Data D) :
    Path6 (atR 0 h (D++E::bank) (X::run X c++P::r)) (off (2*D.length+c+4))
      (atR 5 (h+c+2) (P::run O c++X::D++E::bank) r) := by
  let remain := run X c++P::r
  let p : Int := h-1-(D.length:Int)
  have rp : ∀ x ∈ D, trans6 3 (shade x) = arm (shade (paint6 x)) .left 3 := by
    intro x hx
    rcases ok x hx with rfl|rfl <;> rfl
  have left := scanL6 3 paint6 D (E::bank) (B::remain) (h-1) rp
  rw [atLR] at left
  have back := paint_path true D (E::bank) (B::remain) (p+1) ok
  have hh : p+1+(D.length:Int)=h := by dsimp [p]; omega
  rw [hh] at back
  have move := lender6 (h+1) c (X::D++E::bank) r
  rw [show h+1+(c:Int)+1=h+c+2 by omega] at move
  have repay := Path6.then_R (q:=2) (q':=2) (x:=B) (w:=X) (m:=false) rfl move
  have rise := Path6.then_R (q:=3) (q':=2) (x:=E) (w:=E) (m:=false) rfl (back.append repay)
  have all := Path6.then_L (q:=0) (q':=3) (x:=X) (w:=B) (m:=false) rfl (left.append rise)
  simpa only [remain,atLR,←off_succ,off_sum,
    show D.length+(D.length+(c+1+1)+1)+1=2*D.length+c+4 by omega,
    List.cons_append,List.append_assoc] using all

end Stair28.TwoProtectorFlights
