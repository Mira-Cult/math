import Stair13.PlateLift

namespace Stair13
open TMLib.Generic
open Geometry (LR)
set_option autoImplicit false

def sideAt (q : Fin 7) (h x : Int) : Bool :=
  if x < h then true else if h < x then false else leftBookSide q

def encodedTape (q : Fin 7) (h : Int) (t : Int → Fin 6) (x : Int) : Fin 3 :=
  let j := (x+1) / 2
  book (sideAt q h j) (t j) (Fin.ofNat 2 (((x+1) % 2).toNat))

def encode (q : Fin 7) (c : SplitConfig) : NativeConfig :=
  ⟨some (embedRole q),2*c.head-1+port q,encodedTape q c.head c.tape⟩

def base (h : Int) : Int := 2*h-3

theorem encodedAt (q : Fin 7) (h : Int) (t : Int → Fin 6) (j : Int) (k : Fin 2) :
    encodedTape q h t (2*j-1+(k.val:Int)) = book (sideAt q h j) (t j) k := by
  have b := k.isLt
  have j0 : (2*j-1+(k.val:Int)+1)/2 = j := by omega
  have k0 : (2*j-1+(k.val:Int)+1)%2 = (k.val:Int) := by omega
  simp only [encodedTape,j0,k0,Int.toNat_natCast]
  have fk : Fin.ofNat 2 k.val = k := by
    apply Fin.ext
    simp [Fin.ofNat,Nat.mod_eq_of_lt k.isLt]
  rw [fk]

private theorem slotCases (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide +revert

private theorem cell0 (h : Int) : base h + (0:Int) = 2*(h-1)-1+0 := by simp [base] <;> omega
private theorem cell1 (h : Int) : base h + (1:Int) = 2*(h-1)-1+1 := by simp [base] <;> omega
private theorem cell2 (h : Int) : base h + (2:Int) = 2*h-1+0 := by simp [base] <;> omega
private theorem cell3 (h : Int) : base h + (3:Int) = 2*h-1+1 := by simp [base] <;> omega
private theorem cell4 (h : Int) : base h + (4:Int) = 2*(h+1)-1+0 := by simp [base] <;> omega
private theorem cell5 (h : Int) : base h + (5:Int) = 2*(h+1)-1+1 := by simp [base] <;> omega

/-- Independent block projection, using all six true tape positions. -/
theorem layoutEncoded
    (q : Fin 7) (c : SplitConfig) (h : Int)
    (l b r : Fin 6) (side : Bool)
    (el : c.tape (h-1) = l) (eb : c.tape h = b) (er : c.tape (h+1) = r)
    (sl : sideAt q c.head (h-1) = true)
    (sb : sideAt q c.head h = side)
    (sr : sideAt q c.head (h+1) = false)
    (i : Fin 6) :
    (encode q c).tape (base h+(i.val:Int)) = layout side l b r i := by
  simp only [encode]
  rcases slotCases i with e|e|e|e|e|e <;> subst i
  · change encodedTape q c.head c.tape (base h+0) = book true l 0
    rw [cell0]
    exact (encodedAt q c.head c.tape (h-1) 0).trans (by rw [sl,el])
  · change encodedTape q c.head c.tape (base h+1) = book true l 1
    rw [cell1]
    exact (encodedAt q c.head c.tape (h-1) 1).trans (by rw [sl,el])
  · change encodedTape q c.head c.tape (base h+2) = book side b 0
    rw [cell2]
    exact (encodedAt q c.head c.tape h 0).trans (by rw [sb,eb])
  · change encodedTape q c.head c.tape (base h+3) = book side b 1
    rw [cell3]
    exact (encodedAt q c.head c.tape h 1).trans (by rw [sb,eb])
  · change encodedTape q c.head c.tape (base h+4) = book false r 0
    rw [cell4]
    exact (encodedAt q c.head c.tape (h+1) 0).trans (by rw [sr,er])
  · change encodedTape q c.head c.tape (base h+5) = book false r 1
    rw [cell5]
    exact (encodedAt q c.head c.tape (h+1) 1).trans (by rw [sr,er])

theorem fitsInput (q : Fin 7) (c : SplitConfig) :
    Fits (inputPlate q (c.tape c.head) (c.tape (c.head-1)) (c.tape (c.head+1)))
      (encode q c) (base c.head) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [inputPlate,encode,base]; omega
  · intro i
    exact layoutEncoded q c c.head _ _ _ _ rfl rfl rfl
      (by simp [sideAt] <;> omega) (by simp [sideAt] <;> omega) (by simp [sideAt] <;> omega) i

def newSplit (c : SplitConfig) (a : Arm 7 6 LR) (s : Fin 7) : SplitConfig :=
  ⟨some s, Geometry.line.move a.move c.head,c.write a.write⟩

theorem fitsOutput {s : Fin 7} (c : SplitConfig) (a : Arm 7 6 LR)
    (hs : leftBookSide s = decide (a.move = .left)) :
    Fits (outputPlate a s (c.tape (c.head-1)) (c.tape (c.head+1)))
      (encode s (newSplit c a s)) (base c.head) := by
  refine ⟨rfl, ?_, ?_⟩
  · cases e : a.move <;> simp [outputPlate,encode,newSplit,base,Geometry.line,e] <;> omega
  · intro i
    apply layoutEncoded s (newSplit c a s) c.head _ _ _ _
    · simp [newSplit,Config.write,show c.head-1 ≠ c.head by omega]
    · simp [newSplit,Config.write]
    · simp [newSplit,Config.write,show c.head+1 ≠ c.head by omega]
    · cases e : a.move <;> simp [newSplit,sideAt,Geometry.line,e,hs,
        show c.head-1 < c.head+1 by omega] <;> omega
    · cases e : a.move <;> simp [newSplit,sideAt,Geometry.line,e] <;> omega
    · cases e : a.move <;> simp [newSplit,sideAt,Geometry.line,e,hs,
        show c.head-1 < c.head+1 by omega] <;> omega

theorem encodedOutside (q s : Fin 7) (c : SplitConfig) (a : Arm 7 6 LR) :
    Outside (base c.head) (encode q c) (encode s (newSplit c a s)) := by
  intro x hx
  let j := (x+1)/2
  have side : j < c.head-1 ∨ c.head+1 < j := by
    dsimp [j,base] at *; omega
  have t0 : j ≠ c.head := by omega
  have eqSide : sideAt s (newSplit c a s).head j = sideAt q c.head j := by
    cases em : a.move <;> rcases side with e|e
    · simp [sideAt,newSplit,Geometry.line,em,e,show j < c.head by omega]
    · simp [sideAt,newSplit,Geometry.line,em,show ¬j<c.head-1 by omega,
        show c.head-1<j by omega, show ¬j<c.head by omega,show c.head<j by omega]
    · simp [sideAt,newSplit,Geometry.line,em,show j<c.head+1 by omega,
        show j<c.head by omega]
    · simp [sideAt,newSplit,Geometry.line,em,show ¬j<c.head+1 by omega,e,
        show ¬j<c.head by omega,show c.head<j by omega]
  change book (sideAt s (newSplit c a s).head j) ((c.write a.write) j) _ =
    book (sideAt q c.head j) (c.tape j) _
  rw [eqSide]
  simp [Config.write,t0]

theorem fits_unique {p : Plate} {a b : NativeConfig} {home : Int}
    (ha : Fits p a home) (hb : Fits p b home) (out : Outside home a b) : a = b := by
  have ht : a.tape = b.tape := by
    funext x
    by_cases h : home ≤ x ∧ x < home+6
    · let i : Fin 6 := ⟨(x-home).toNat,by omega⟩
      have he : x=home+(i.val:Int) := by dsimp [i]; omega
      rw [he,ha.ink i,hb.ink i]
    · exact (out x (by omega)).symm
  have hs := ha.state.trans hb.state.symm
  have hh := ha.head.trans hb.head.symm
  cases a; cases b
  simp_all

end Stair13
