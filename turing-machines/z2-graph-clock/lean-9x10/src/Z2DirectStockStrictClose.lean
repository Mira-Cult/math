import Z2DirectStockStock
import Z2DirectStockStrictPass
namespace Z2DirectStockStrictClose
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2DirectStockStock (kick scanLeft scanRight)
open Z2DonorBody93Exact (Corridor)
local notation "raw17" => Z2DirectStockCold.raw

def closed (t : Int→Nat) (h E : Int) :=
  patch (patch (patch t E 2) (E+1) 1) (h+1) 1

/-- No loan: the dedicated heading turn restores the first stamp directly. -/
theorem restore (b : Int→Nat) (h : Int) (heading : b h=7) (first : b (h+1)=5) :
    Trace (C 3 (h+1) b) 3 (C 7 (h+2) (patch b (h+1) 1)) [] := by
  have prev : Trace (C 3 (h+1) b) 1 (C 3 h b) [] := by
    have p := kick (d:=.left) (q:=3) (q':=3) (b:=5) (h':=h)
      first (by decide) (by simp [Direction.move])
    rwa [←first,patch_self] at p
  have turn : Trace (C 3 h b) 1 (C 113 (h+1) b) [] := by
    have p := kick (d:=.right) (q:=3) (q':=113) (b:=7) (h':=h+1) heading (by decide) rfl
    rwa [←heading,patch_self] at p
  have done : Trace (C 113 (h+1) b) 1 (C 7 (h+2) (patch b (h+1) 1)) [] :=
    kick (d:=.right) first (by decide) (by simp [Direction.move]; omega)
  exact (prev.comp turn).comp done

theorem finishWave (t : Int→Nat) (h c : Int) (q : Nat) (n : Nat)
    (mode : q=8 ∨ q=14) (width : h+1<c) (atH : t h=7) (atNext : t (h+1)=5)
    (last : t c=5) (tail : Corridor [1,2,3] t c (c+(n:Int)+1))
    (back : ∀ x, h+1<x → x<c+(n:Int)+1 → t x∈[1,2,3,4,5])
    (blank : ∀ x,c+(n:Int)+1≤x → t x=0) :
    Trace (C q c t) (n+(c+(n:Int)+1-h).toNat+5)
      (C 7 (h+2) (closed t h (c+(n:Int)+1))) [] ∧
      closed t h (c+(n:Int)+1) h=7 := by
  let E := c+(n:Int)+1
  let a := patch t E 2
  let b := patch a (E+1) 1
  have small : h+1<E := by dsimp [E]; omega
  have initial : Trace (C q c t) 1 (C 1 (c+1) t) [] := by
    have ra : raw17 q 5=some ⟨5,.right,.work 1,none⟩ := by
      rcases mode with rfl|rfl <;> decide
    have z := kick (d:=.right) (h':=c+1) last ra rfl
    rwa [←last,patch_self] at z
  have forward := scanRight 1 (c+1) E t (by dsimp [E]; omega) (by
    intro x lo hi
    have e := tail x (by omega) hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with a|a|a <;> rw [a] <;> decide)
  have author : Trace (C 1 E t) 1 (C 2 (E+1) a) [] :=
    kick (d:=.right) (blank E (by omega)) (by decide) rfl
  have take : Trace (C 2 (E+1) a) 1 (C 3 E b) [] := by
    have zero : a (E+1)=0 := by simp [a,patch,show E+1≠E by omega,blank (E+1) (by omega)]
    exact kick (d:=.left) zero (by decide) (by simp [Direction.move])
  have rev := scanLeft 3 E (h+1) b (by omega) (by
    intro x lo hi
    by_cases atE:x=E
    · rw [atE,show b E=2 by simp [b,a,patch,show E≠E+1 by omega]]; decide
    · rw [show b x=t x by simp [b,a,patch,atE,show x≠E+1 by omega]]
      have e := back x lo (by omega)
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with a|a|a|a|a <;> rw [a] <;> decide)
  have nx : b (h+1)=5 := by simp [b,a,patch,atNext,show h+1≠E by omega,show h+1≠E+1 by omega]
  have here : b h=7 := by simp [b,a,patch,atH,show h≠E by omega,show h≠E+1 by omega]
  have pay : Trace (C 3 (h+1) b) 3 (C 7 (h+2) (closed t h E)) [] :=
    restore b h here nx
  have whole := (((((initial.comp forward).comp author).comp take).comp rev).comp pay)
  rw [show 1+(E-(c+1)).toNat+1+1+(E-(h+1)).toNat+3=n+(E-h).toNat+5 by dsimp [E] at *; omega] at whole
  refine ⟨whole,?_⟩
  change closed t h E h=7
  simp [closed,patch,atH,show h≠h+1 by omega,show h≠E by omega,show h≠E+1 by omega]

end Z2DirectStockStrictClose
#print axioms Z2DirectStockStrictClose.finishWave
#print axioms Z2DirectStockStrictClose.restore
