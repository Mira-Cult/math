import ApertureDiagramStackOps

/-! Expressions on model numbers: wire selection, hits in either direction and digit dispatch. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

def shiftLink (z : Q B) := encode (numeral B 0) (encode z (numeral B 0))

theorem ap_shiftLink (z : Code.E) (s : Q B) :
    one (Code.shiftLink z) s =
      shiftLink (one z s) := by
  simp only [Code.shiftLink,shiftLink,ap_pair,ap_const]

def pin (c : Bool) (z : Q B) := if c then liftCode true (shiftLink (one Code.pred z)) else shiftLink z

theorem ap_pin (c : Bool) (z : Code.E) (s : Q B) :
    one (Code.pin c z) s =
      pin c (one z s) := by
  cases c <;> simp only [Code.pin,pin,ap_liftCode,ap_shiftLink,ap_one,ite_true,ite_false,Bool.false_eq_true]

def send (d : Nat) (c : Bool) (x k z : Q B) :=
  let g := makeGuard (numeral B d) (pin c z) (numeral B 1) x
  let data := push (numeral B (Code.bit c)) (encode z g)
  ret (protect d (make 3 data data)) k

theorem ap_send (d : Nat) (c : Bool) (x k z : Code.E) (s : Q B) :
    one (Code.send d c x k z) s =
      send d c (one x s) (one k s) (one z s) := by
  simp only [Code.send,send,ap_makeGuard,ap_const,ap_pin,ap_cons,ap_pair,ap_ret,ap_protect,ap_make]

def keepPayload (d : Nat) (c : Bool) (z k u : Q B) :=
  ifEq (tag u) (numeral B 1) (numeral B 1)
    (ifEq (tag u) (numeral B 2) (numeral B 1)
      (ret (makeGuard (numeral B d) (pin c z) (numeral B 0) u) k))

theorem ap_keepPayload (d : Nat) (c : Bool) (z k u : Code.E) (s : Q B) :
    one (Code.keepPayload d c z k u) s =
      keepPayload d c (one z s) (one k s) (one u s) := by
  simp only [Code.keepPayload,keepPayload,ap_eq,ap_tag,ap_const,ap_block,ap_ret,ap_makeGuard,ap_pin]

def receive (d : Nat) (c : Bool) (x k z : Q B) :=
  let a := second (protect d x)
  ifZero a (numeral B 1) (ifEq (head a) (numeral B (Code.bit c))
    (ifEq (first (tail a)) z (keepPayload d c z k (second (tail a))) (numeral B 1)) (numeral B 1))

theorem ap_receive (d : Nat) (c : Bool) (x k z : Code.E) (s : Q B) :
    one (Code.receive d c x k z) s =
      receive d c (one x s) (one k s) (one z s) := by
  simp only [Code.receive,receive,ap_right,ap_protect,ap_zero,ap_block,ap_eq,ap_hd,ap_const,ap_left,ap_tl,ap_keepPayload]

def hitCode (d : Nat) (c : Bool) (x k z r : Q B) :=
  let go := ifZero r (receive d c x k z) (send d c x k z)
  if c then ifZero z (numeral B 1) go else go

theorem ap_hitCode (d : Nat) (c : Bool) (x k z r : Code.E) (s : Q B) :
    one (Code.hitCode d c x k z r) s =
      hitCode d c (one x s) (one k s) (one z s) (one r s) := by
  cases c <;> simp only [Code.hitCode,hitCode,ap_zero,ap_receive,ap_send,ap_block,ite_true,ite_false,Bool.false_eq_true]

def wireCode (d : Nat) (x k w z r a : Q B) :=
  let j := two Code.remainder a (ifZero w (numeral B 3) (numeral B 5))
  let u := one Code.pred w
  let data := encode z (encode r x)
  ifZero j (ret (makeGuard (numeral B d) (gapCode z) (neg r) x) k)
    (ifEq j (numeral B 1) (hitCode d false x k z r)
      (ifEq j (numeral B 2) (hitCode d true x k z r)
        (ifEq j (numeral B 3) (ret (protect d (make 5 (encode u (encode u data)))) k)
          (ret (protect d (make 6 (encode u data))) k))))

theorem ap_wireCode (d : Nat) (x k w z r a : Code.E) (s : Q B) :
    one (Code.wireCode d x k w z r a) s =
      wireCode d (one x s) (one k s) (one w s) (one z s) (one r s) (one a s) := by
  simp only [Code.wireCode,wireCode,ap_two,ap_zero,ap_const,ap_one,ap_pair,ap_ret,ap_makeGuard,ap_gapCode,ap_neg,ap_eq,ap_hitCode,ap_protect,ap_make]

def launchCode (d : Nat) (x k a : Q B) :=
  let initial := prepend (protect d (numeral B (Code.box .dot))) (numeral B (Code.pool []))
  ret x (put 1 (encode a initial) (put 9 (numeral B 0) k))

theorem ap_launchCode (d : Nat) (x k a : Code.E) (s : Q B) :
    one (Code.launchCode d x k a) s =
      launchCode d (one x s) (one k s) (one a s) := by
  simp only [Code.launchCode,launchCode,ap_prepend,ap_protect,ap_const,ap_ret,ap_push,ap_pair]

def continueCode (d : Nat) (x k u : Q B) :=
  ret x (put 1 u (put 3 (protect d x) k))

theorem ap_continueCode (d : Nat) (x k u : Code.E) (s : Q B) :
    one (Code.continueCode d x k u) s =
      continueCode d (one x s) (one k s) (one u s) := by
  simp only [Code.continueCode,continueCode,ap_ret,ap_push,ap_protect]

def transportCode (x k u : Q B) :=
  ret (makeGuard (first u) (first (second u)) (second (second u)) x) k

theorem ap_transportCode (x k u : Code.E) (s : Q B) :
    one (Code.transportCode x k u) s =
      transportCode (one x s) (one k s) (one u s) := by
  simp only [Code.transportCode,transportCode,ap_ret,ap_makeGuard,ap_left,ap_right]

def openCode (d : Nat) (x k : Q B) := ret (protect d x) (put 4 (numeral B 0) k)

theorem ap_openCode (d : Nat) (x k : Code.E) (s : Q B) :
    one (Code.openCode d x k) s =
      openCode d (one x s) (one k s) := by
  simp only [Code.openCode,openCode,ap_ret,ap_protect,ap_push,ap_const]

def loopCode (d : Nat) (x k u : Q B) :=
  ifZero (first u) (ret x k)
    (ret x (put 3 (protect d (second u)) (put 8 (encode (one Code.pred (first u)) (second u)) k)))

theorem ap_loopCode (d : Nat) (x k u : Code.E) (s : Q B) :
    one (Code.loopCode d x k u) s =
      loopCode d (one x s) (one k s) (one u s) := by
  simp only [Code.loopCode,loopCode,ap_zero,ap_left,ap_ret,ap_push,ap_protect,ap_right,ap_pair,ap_one]

def askCode (d : Nat) (k f a : Q B) :=
  ret (protect d (make 7 (encode a (numeral B 1))))
    (put 3 (protect d f) (put 9 (numeral B 0) k))

theorem ap_askCode (d : Nat) (k f a : Code.E) (s : Q B) :
    one (Code.askCode d k f a) s =
      askCode d (one k s) (one f s) (one a s) := by
  simp only [Code.askCode,askCode,ap_ret,ap_protect,ap_make,ap_pair,ap_const,ap_push]

def dispatch (d : Nat) (x k op a : Q B) :=
  let t := first op
  let u := second op
  ifEq t (numeral B 0) (launchCode d x k a)
    (ifEq t (numeral B 1) (buildCode d x k a (first u) (second u))
    (ifEq t (numeral B 2) (continueCode d x k u)
    (ifEq t (numeral B 3) (callCode d x k u)
    (ifEq t (numeral B 4) (openingCode d x k)
    (ifEq t (numeral B 5) (openCode d x k)
    (ifEq t (numeral B 6) (transportCode x k u)
    (ifEq t (numeral B 7) (wireCode d x k (first u) (first (second u)) (second (second u)) a)
    (ifEq t (numeral B 8) (loopCode d x k u)
    (ifEq t (numeral B 9) (observeCode d x k)
      (askCode d k u a))))))))))

theorem ap_dispatch (d : Nat) (x k op a : Code.E) (s : Q B) :
    one (Code.dispatch d x k op a) s =
      dispatch d (one x s) (one k s) (one op s) (one a s) := by
  simp only [Code.dispatch,dispatch,ap_left,ap_right,ap_eq,ap_const,ap_launchCode,ap_buildCode,ap_continueCode,ap_callCode,ap_openingCode,ap_openCode,ap_transportCode,ap_wireCode,ap_loopCode,ap_observeCode,ap_askCode]

end
end Aperture.Names.Mixed.Numerics.Machine
