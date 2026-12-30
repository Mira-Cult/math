import PrimitiveDescent.Internal.PRDescentMarks
import PrimitiveDescent.Internal.PRDescentConstruct

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source

/-- Canonical source codes: the constructor fields only. A set variable
    uses the positive *full* level as its tag, a number term the tag zero. -/
def num : NumTm → Nat
  | .var i => encode 0 i
  | .zero => encode 1 0
  | .succ a => encode 2 (num a)
  | .add a b => encode 3 (encode (num a) (num b))
  | .mul a b => encode 4 (encode (num a) (num b))

def term : Tm → Nat
  | .num x => encode 0 (num x)
  | .setVar s i => encode (s.level+1) i

def form : Fm → Nat
  | .bot => encode 0 0
  | .eq s x y => encode 1 (encode s.level (encode (term x) (term y)))
  | .mem s x y => encode 2 (encode s.level (encode (term x) (term y)))
  | .neg a => encode 3 (form a)
  | .imp a b => encode 4 (encode (form a) (form b))
  | .and a b => encode 5 (encode (form a) (form b))
  | .or a b => encode 6 (encode (form a) (form b))
  | .all s a => encode 7 (encode s.level (form a))
  | .ex s a => encode 8 (encode s.level (form a))

def axiomNo : PAAxiom → Nat
  | .succNeZero => 0
  | .succInj => 1
  | .addZero => 2
  | .addSucc => 3
  | .mulZero => 4
  | .mulSucc => 5

def incAt (s t i : E) := eqIf s t (inc i) i
def chosen (s i t : E) :=
  chooseZero (left t) (constant 0)
    (eqIf s (left t) (eqIf i (right t) (constant 1) (constant 0)) (constant 0))

theorem sameLevel {s t : SortTy} : (s.level = t.level) ↔ s = t :=
  ⟨SortTy.level_injective,by rintro rfl;rfl⟩

theorem incSpec {s t i : E} {z k : Nat} {a b : SortTy}
    (e : unary s z = a.level) (h : unary t z = b.level) (m : unary i z = k) :
    unary (incAt s t i) z = under a b k := by
  simp only [incAt,clock_code,e,h,m,sameLevel,under]

theorem chosenSpec {s i t : E} {z k : Nat} {a : SortTy} {v : Tm}
    (e : unary s z = a.level) (h : unary i z = k) (m : unary t z = term v) :
    unary (chosen s i t) z = Aperture.Code.bit (Source.chosen a k v) := by
  cases v with
  | num => simp [chosen,clock_code,m,term,Aperture.Code.bit,Source.chosen]
  | setVar b j =>
    have eq : a.level = b.level+1 ↔ a = .set b := sameLevel (t:=.set b)
    simp [chosen,clock_code,e,h,m,term,eq,Aperture.Code.bit,Source.chosen]
    by_cases x : a = .set b <;> simp [x]

#print axioms chosenSpec

end Aperture.Graded.PrimitiveDescent.Walk