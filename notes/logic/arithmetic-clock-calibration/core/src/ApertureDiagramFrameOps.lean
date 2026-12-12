import ApertureDiagramInstructions

/-! Expressions on model numbers: link flags, cache movement, guards and pool entries. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

def neg (x : Q B) := ifZero x (numeral B 1) (numeral B 0)

theorem ap_neg (x : Code.E) (s : Q B) :
    one (Code.neg x) s =
      neg (one x s) := by
  simp only [Code.neg,neg,ap_zero,ap_const]

def liftCode (b : Bool) (m : Q B) :=
  encode (S (first m)) (encode (first (second m)) (push (numeral B (Code.bit b)) (second (second m))))

theorem ap_liftCode (b : Bool) (m : Code.E) (s : Q B) :
    one (Code.liftCode b m) s =
      liftCode b (one m s) := by
  simp only [Code.liftCode,liftCode,ap_pair,ap_inc,ap_left,ap_right,ap_cons,ap_const]

def gapCode (z : Q B) :=
  two (Code.iterate (Code.liftCode false (.proj 0))) z (numeral B (Code.link (.shift 1)))

theorem ap_gapCode (z : Code.E) (s : Q B) :
    one (Code.gapCode z) s =
      gapCode (one z s) := by
  simp only [Code.gapCode,gapCode,ap_two,ap_const]

def getCode (r c m i : Q B) :=
  let depth := first m
  let n := first (second m)
  let f := item (second (second m)) i
  let yes := S i
  let no := numeral B 0
  let flagged := ifZero f yes
    (ifEq f (numeral B 1) (ifZero c yes no) (ifZero c no yes))
  ifLt i depth flagged
    (ifZero r (S (sum i n)) (ifLt i (sum depth n) no (S (diff i n))))

theorem ap_getCode (r c m i : Code.E) (s : Q B) :
    one (Code.getCode r c m i) s =
      getCode (one r s) (one c s) (one m s) (one i s) := by
  simp only [Code.getCode,getCode,ap_left,ap_right,ap_entry,ap_inc,ap_const,ap_zero,ap_eq,ap_lt,ap_add,ap_sub]

def shiftSummary (m r v : Q B) :=
  let c := ifZero (head v) (numeral B 0) (numeral B 1)
  let j := getCode r c m (first (tail v))
  let keep := push c (encode (one Code.pred j) (second (tail v)))
  let z : Q B := numeral B 0
  ifZero v z (ifZero j z (ifZero c keep
    (ifEq (getCode r z m z) (numeral B 1) keep z)))

theorem ap_shiftSummary (m r v : Code.E) (s : Q B) :
    one (Code.shiftSummary m r v) s =
      shiftSummary (one m s) (one r s) (one v s) := by
  simp only [Code.shiftSummary,shiftSummary,ap_zero,ap_hd,ap_const,ap_getCode,ap_left,ap_tl,ap_cons,ap_pair,ap_one,ap_right,ap_eq]

def make (tag : Nat) (args : Q B) (v : Q B := numeral B 0) := encode (encode (numeral B tag) args) v

theorem ap_make (tag : Nat) (args : Code.E) (v : Code.E) (s : Q B) :
    one (Code.make tag args v) s =
      make tag (one args s) (one v s) := by
  simp only [Code.make,make,ap_pair,ap_const]

def makeGuard (h m r f : Q B) :=
  make 9 (encode h (encode m (encode r f))) (shiftSummary m r (second f))

theorem ap_makeGuard (h m r f : Code.E) (s : Q B) :
    one (Code.makeGuard h m r f) s =
      makeGuard (one h s) (one m s) (one r s) (one f s) := by
  simp only [Code.makeGuard,makeGuard,ap_make,ap_pair,ap_shiftSummary,ap_right]

def protect (d : Nat) (f : Q B) :=
  makeGuard (numeral B d) (numeral B (Code.link (.shift 0))) (numeral B 0) f

theorem ap_protect (d : Nat) (f : Code.E) (s : Q B) :
    one (Code.protect d f) s =
      protect d (one f s) := by
  simp only [Code.protect,protect,ap_makeGuard,ap_const]

def prepend (x l : Q B) := encode (S (first l)) (push x (second l))

theorem ap_prepend (x l : Code.E) (s : Q B) :
    one (Code.prepend x l) s =
      prepend (one x s) (one l s) := by
  simp only [Code.prepend,prepend,ap_pair,ap_inc,ap_left,ap_cons,ap_right]

def movePool (d : Nat) (l : Q B) :=
  encode (first l) (two (Code.mapCode (Code.moveSlot d)) (first l) (second l))

theorem ap_movePool (d : Nat) (l : Code.E) (s : Q B) :
    one (Code.movePool d l) s =
      movePool d (one l s) := by
  simp only [Code.movePool,movePool,ap_pair,ap_left,ap_two,ap_right]

end
end Aperture.Names.Mixed.Numerics.Machine
