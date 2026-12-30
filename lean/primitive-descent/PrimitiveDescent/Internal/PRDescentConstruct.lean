import PrimitiveDescent.Internal.PRDescentWalk

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf constant inc add)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

def fuel (x : Nat) := 4*x
def four (x : E) := add (add x x) (add x x)
def maximum (x y : E) := ltIf x y y x

@[clock_code] theorem fourSpec (x : E) (s) : unary (four x) s = fuel (unary x s) := by
  simp only [four,fuel,clock_code];omega
@[clock_code] theorem maxSpec (x y : E) (s) :
    unary (maximum x y) s = max (unary x s) (unary y s) := by
  simp only [maximum,clock_code]
  split <;> omega

theorem spare (i j : Nat) : encode i j = i + j + (tri (i+j) - (i+j)) + j := by
  have lo : ∀ m, m ≤ tri m := by
    intro m
    cases m with
    | zero => exact Nat.le_refl _
    | succ n => rw [tri];omega
  unfold encode
  rw [Nat.add_sub_of_le (lo _)]

def wire : Wire g → Nat
 | .blank => encode 0 (encode 0 0)
 | .hit c => encode 0 (encode 1 c.val)
 | .arr u v => encode (max u.height v.height + 1) (encode 2 (encode (wire u) (wire v)))
 | .pair u => encode (u.height+1) (encode 3 (wire u))

def prog : Prog g → Nat
 | .var i => encode 0 (encode 0 (encode 0 i))
 | .bind p => encode (p.height+1) (encode p.width (encode 1 (prog p)))
 | .feed p q => encode (max p.height q.height+1)
     (encode (max p.width q.width) (encode 2 (encode (prog p) (prog q))))
 | .seal p u => encode (p.height+1)
     (encode (max p.width u.height) (encode 3 (encode (prog p) (wire u))))
 | .replay p => encode (p.height+1) (encode p.width (encode 4 (prog p)))

@[clock_code] theorem wireHeight (w : Wire g) : (decode (wire w)).1 = w.height := by
  cases w <;> simp only [wire,decoded,Raw.Wire.height]
@[clock_code] theorem progHeight (p : Prog g) : (decode (prog p)).1 = p.height := by
  cases p <;> simp only [prog,decoded,Raw.Prog.height]
@[clock_code] theorem progWidth (p : Prog g) : (decode (decode (prog p)).2).1 = p.width := by
  cases p <;> simp only [prog,decoded,Raw.Prog.width]

def blank : E := constant 0
def hit (c : E) := pair (constant 0) (pair (constant 1) c)
def arr (x y : E) :=
  pair (inc (maximum (left x) (left y))) (pair (constant 2) (pair x y))
def box (x : E) := pair (inc (left x)) (pair (constant 3) x)
def vari (i : E) := pair (constant 0) (pair (constant 0) (pair (constant 0) i))
def bind (x : E) := pair (inc (left x)) (pair (left (right x)) (pair (constant 1) x))
def feed (x y : E) := pair (inc (maximum (left x) (left y)))
  (pair (maximum (left (right x)) (left (right y))) (pair (constant 2) (pair x y)))
def sealP (x w : E) := pair (inc (left x))
  (pair (maximum (left (right x)) (left w)) (pair (constant 3) (pair x w)))
def replay (x : E) := pair (inc (left x)) (pair (left (right x)) (pair (constant 4) x))

variable {x y w : E} {s i : Nat} {u v : Wire g} {p q : Prog g}
theorem blankSpec (s : Nat) : unary blank s = wire (g:=g) .blank := rfl
theorem hitSpec (c : Fin (g+1)) (h : unary x s = c.val) : unary (hit x) s = wire (.hit c) := by
  simp only [hit,clock_code,h,wire]
theorem arrSpec (h : unary x s = wire u) (k : unary y s = wire v) :
    unary (arr x y) s = wire (.arr u v) := by
  rw [wire];simp only [arr,clock_code,h,k]
theorem boxSpec (h : unary x s = wire u) : unary (box x) s = wire (.pair u) := by
  rw [wire];simp only [box,clock_code,h]
theorem varSpec (g : Nat) (h : unary x s = i) : unary (vari x) s = prog (g:=g) (.var i) := by
  simp only [vari,clock_code,h,prog]
theorem bindSpec (h : unary x s = prog p) : unary (bind x) s = prog (.bind p) := by
  rw [prog];simp only [bind,clock_code,h]
theorem feedSpec (h : unary x s = prog p) (k : unary y s = prog q) :
    unary (feed x y) s = prog (.feed p q) := by
  rw [prog];simp only [feed,clock_code,h,k]
theorem sealSpec (h : unary x s = prog p) (k : unary w s = wire u) :
    unary (sealP x w) s = prog (.seal p u) := by
  rw [prog];simp only [sealP,clock_code,h,k]
theorem replaySpec (h : unary x s = prog p) : unary (replay x) s = prog (.replay p) := by
  rw [prog];simp only [replay,clock_code,h]

#print axioms feedSpec
#print axioms sealSpec
end Aperture.Graded.PrimitiveDescent.Walk