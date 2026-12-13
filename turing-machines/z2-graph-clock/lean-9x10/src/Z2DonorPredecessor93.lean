import Z2Prelude93DonorAdmission
import Z2DonorSchedule93Exact

namespace Z2DonorPredecessor93
open TMLib.Sparse Z2WarmExact
open Z2DonorSchedule93Exact Z2DonorLedger93Exact
open Z2StrictHeader93Exact Z2HeaderWave93Exact Z2HeaderCaller93Exact
open Z2Prelude93DonorAdmission Z2CountedExact Z2CanonicalCut

structure Owned (last h E : Int) (t : Tape) : Prop where
  cursor : h ≤ last
  extent : last < E
  cutoff : t last = 5
  headPred : t (h-1) ≠ 1
  endPred : t (E-1) ≠ 1
  rods : ∀ x, last < x → x < E → t x = 3 → t (x-1) ≠ 1

theorem appendOwned {last h E : Int} {t : Tape}
    (g : Owned last h E t) (hL : h < last)
    {src dst : Nat} (s : t h=src) (sa : src≠1) (da : dst≠1) :
    Owned last (h+1) (E+1) (patch t E dst) := by
  have hE := g.extent
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · simpa [patch, show last≠E by omega] using g.cutoff
  · simpa [patch, show h≠E by omega, s] using sa
  · simpa [patch] using da
  · intro x lx xe xr
    by_cases xE : x=E
    · subst x
      simpa [patch, show E-1≠E by omega] using g.endPred
    · rw [show patch t E dst x=t x by simp [patch,xE]] at xr
      simpa [patch, show x-1≠E by omega] using g.rods x lx (by omega) xr

theorem suppressOwned {last h E : Int} {t : Tape}
    (g : Owned last h E t) (hL : h < last) :
    Owned last (h+1) E (patch t h 3) := by
  have hE := g.extent
  refine ⟨by omega, hE, ?_, ?_, ?_, ?_⟩
  · simpa [patch, show last≠h by omega] using g.cutoff
  · simp [patch]
  · simpa [patch, show E-1≠h by omega] using g.endPred
  · intro x lx xe xr
    rw [show patch t h 3 x=t x by simp [patch,show x≠h by omega]] at xr
    simpa [patch, show x-1≠h by omega] using g.rods x lx xe xr

theorem creditedOwned {last h : Int} {t : Tape} {n : Nat}
    (g : Owned last h (h+(n:Int)+1) t) (hL : h < last) :
    Owned last (h+1) (h+(n:Int)+3+((headings t h n).length:Int)) (creditedOutput t h n) := by
  have hE := g.extent
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_⟩
  · simpa [creditedOutput,show last≠h by omega,show ¬ h+(n:Int)+1≤last by omega] using g.cutoff
  · simp [creditedOutput]
  · rw [creditedOutput, if_neg (by omega), if_pos ⟨by omega, by omega⟩]
    decide
  · intro x lx xe xR
    have xl : x≠h := by omega
    by_cases ex : h+(n:Int)+1≤x
    · rw [creditedOutput,if_neg xl,if_pos ⟨ex,xe⟩] at xR
      contradiction
    · rw [creditedOutput,if_neg xl,if_neg (by omega)] at xR
      rw [creditedOutput,if_neg (by omega),if_neg (by omega)]
      exact g.rods x lx (by omega) xR

theorem strictOwned {last h E : Int} {t : Tape} {w out : List Nat}
    (g : Owned last h E t) (atLast : last=h+1+(w.length:Int))
    (outLength : out.length=w.length)
    (strictNonempty : 0<w.length) :
    Owned last (h+2) (E+2) (closeTape (overlay (patch t h 7) (h+1) out) h E) := by
  have hL : h+1<last := by omega
  have hE := g.extent
  let u := overlay (patch t h 7) (h+1) out
  have same (x : Int) (lx : last≤x) : u x=t x := by
    dsimp [u]
    rw [overlayOutside _ _ _ _ (Or.inr (by omega))]
    simp [patch,show x≠h by omega]
  have unchanged (x : Int) (lx : last≤x) (ex : x<E) : closeTape u h E x=t x := by
    simp [closeTape,patch,show x≠h+1 by omega,show x≠h by omega,
       show x≠E+1 by omega,show x≠E by omega,same x lx]
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · rw [show closeTape (overlay (patch t h 7) (h+1) out) h E last=closeTape u h E last by rfl,
        unchanged last (by omega) hE]
    exact g.cutoff
  · change closeTape u h E (h+2-1) ≠ 1
    rw [show h+2-1=h+1 by omega]
    simp [closeTape,patch]
  · change closeTape u h E (E+2-1) ≠ 1
    rw [show E+2-1=E+1 by omega]
    simp [closeTape,patch,show E+1≠h+1 by omega,show E+1≠h by omega]
  · intro x lx xe xr
    change closeTape u h E x=3 at xr
    change closeTape u h E (x-1)≠1
    by_cases q : x<E
    · rw [unchanged x (by omega) q] at xr
      rw [unchanged (x-1) (by omega) (by omega)]
      exact g.rods x lx q xr
    · have alt : x=E ∨ x=E+1 := by omega
      rcases alt with e|e
      · rw [e] at xr
        simp [closeTape,patch,show E≠h by omega,show E≠h+1 by omega,show E≠E+1 by omega] at xr
      · rw [e] at xr
        simp [closeTape,patch,show E+1≠h by omega,show E+1≠h+1 by omega] at xr

theorem ownedAtEntry {t : Tape} {last h E : Int}
    (cursor : h≤last) (endB : last<E) (p : t (h-1)≠1) (fence : t last=5)
    (right : ∀ x, last<x → x<E → t x=2 ∨ t x=3) :
    Owned last h E t := by
  have neq (x : Int) (lo : last≤x) (hi : x<E) : t x≠1 := by
    by_cases eq : x=last
    · simp [eq, fence]
    · rcases right x (by omega) hi with v|v <;> simp [v]
  exact ⟨cursor,endB,fence,p,neq (E-1) (by omega) (by omega),
         fun x z e _ => neq (x-1) (by omega) (by omega)⟩


theorem scheduleOwned {last h E E' : Int} {t u : Tape}
    (p : Schedule last h E t E' u) (g : Owned last h E t) :
    Owned last last E' u := by
  induction p with
  | ready => exact g
  | skipR behind _ _ ih => exact ih (suppressOwned g behind)
  | @copyX h E' t result n behind ink _ _ _ ih =>
    apply ih
    rw [show h+(n:Int)+2=(h+(n:Int)+1)+1 by omega]
    exact appendOwned g behind ink (by decide) (by decide)
  | @copyR h E' t result n behind ink _ _ _ ih =>
    apply ih
    rw [show h+(n:Int)+2=(h+(n:Int)+1)+1 by omega]
    exact appendOwned g behind ink (by decide) (by decide)
  | credit behind _ _ _ _ ih => exact ih (creditedOwned g behind)
  | @header h w out E' t result f tailLen atLast ink lastInk roster reading op right blank _ ih =>
    have len := (passExact t (h+1) .first (modeOf f) w out reading op).1
    have pos : 0<w.length := by cases w with
      | nil => cases f <;> simp [pass,modeOf] at op
      | cons a b => simp
    apply ih
    rw [show last+(tailLen:Int)+3=(last+(tailLen:Int)+1)+2 by omega]
    exact strictOwned g atLast len pos

theorem initialOwned {t : Tape} {a : Nat → Int} {w i : Nat} {d : Int}
    (g : NonWarmCut t a w i d) :
    let j := i-(offsets t (a i) d).length
    Owned (a i) (a j+1) d (donorTape t a i d) := by
  let j := i-(offsets t (a i) d).length
  have en := exactEntry g
  change Owned (a i) (a j+1) d (donorTape t a i d)
  apply ownedAtEntry
  · have hh := g.layout.order j i en.pivotIndex (by have := g.index; omega)
    omega
  · exact g.above
  · rw [show a j+1-1=a j by omega, en.pivotHeader]
    decide
  · exact en.lastHeading
  · intro x lx xd
    rw [en.lastBody x lx xd]
    exact g.layout.body i g.index x lx (by have := g.below; omega)


def NoHeaderRod (previous : Nat) : List Nat → Prop
  | [] => True
  | x::xs => (previous≠1 ∨ x≠3) ∧ NoHeaderRod x xs

theorem plainRod {w : List Nat} (body : PlainBody w) {p : Nat} (safe : p≠1) :
    NoHeaderRod p w := by
  induction w generalizing p with
  | nil => trivial
  | cons x xs ih =>
    have atx := body x (by simp)
    have xn : x≠1 := by omega
    exact ⟨Or.inl safe,ih (fun y ys => body y (List.mem_cons_of_mem x ys)) xn⟩

theorem plainToNext {w tail : List Nat} (body : PlainBody w) {p : Nat} (safe : p≠1)
    (after : NoHeaderRod 1 tail) :
    NoHeaderRod p (w ++ 1::tail) := by
  induction w generalizing p with
  | nil =>
    change (p≠1 ∨ (1:Nat)≠3) ∧ NoHeaderRod 1 tail
    exact ⟨Or.inl safe,after⟩
  | cons x xs ih =>
    have atx := body x (by simp)
    have xn : x≠1 := by omega
    change (p≠1 ∨ x≠3) ∧ NoHeaderRod x (xs ++ 1::tail)
    exact ⟨Or.inl safe,ih (fun y ys => body y (List.mem_cons_of_mem x ys)) xn⟩

theorem freshPredecessor {w : List Nat} (r : FreshRoster w) : NoHeaderRod 1 w := by
  induction r with
  | last body => exact ⟨Or.inr (by decide),plainRod body (by decide)⟩
  | more body _ ih => exact ⟨Or.inr (by decide),plainToNext body (by decide) ih⟩

#print axioms freshPredecessor
#print axioms initialOwned
#print axioms scheduleOwned
end Z2DonorPredecessor93
