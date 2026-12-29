import FiniteOrderAnalysis.Internal.AperturePaneModelFaces

/-! Read the current width as a diagram number, not a fixed numeral. -/
namespace Aperture.Names.Mixed.Numerics.Pane.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.BasalColours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical

def send (d : Q B) (c x k z : Q B) :=
  let g := makeGuard d (pin c z) (numeral B 1) x
  let data := push c (encode z g)
  ret (protect d (make 3 data data)) k

theorem ap_send (d : Code.E) (c x k z : Code.E) (s : Q B) :
    one (Graded.Wide.send d c x k z) s =
      send (one d s) (one c s) (one x s) (one k s) (one z s) := by
  simp only [Graded.Wide.send,send,ap_makeGuard,ap_const,ap_pin,ap_cons,ap_pair,ap_ret,ap_protect,ap_make]

def keepPayload (d : Q B) (c z k u : Q B) :=
  ifEq (BasalColours.Machine.tag u) (numeral B 1) (numeral B 1)
    (ifEq (BasalColours.Machine.tag u) (numeral B 2) (numeral B 1)
      (ret (makeGuard d (pin c z) (numeral B 0) u) k))

theorem ap_keepPayload (d : Code.E) (c z k u : Code.E) (s : Q B) :
    one (Graded.Wide.keepPayload d c z k u) s =
      keepPayload (one d s) (one c s) (one z s) (one k s) (one u s) := by
  simp only [Graded.Wide.keepPayload,keepPayload,ap_eq,ap_tag,ap_const,ap_gblock,ap_ret,ap_makeGuard,ap_pin]

def receive (d : Q B) (c x k z : Q B) :=
  let a := second (protect d x)
  ifZero a (numeral B 1) (ifEq (head a) c
    (ifEq (first (tail a)) z (keepPayload d c z k (second (tail a))) (numeral B 1)) (numeral B 1))

theorem ap_receive (d : Code.E) (c x k z : Code.E) (s : Q B) :
    one (Graded.Wide.receive d c x k z) s =
      receive (one d s) (one c s) (one x s) (one k s) (one z s) := by
  simp only [Graded.Wide.receive,receive,ap_right,ap_protect,ap_zero,ap_gblock,ap_eq,ap_hd,ap_left,ap_tl,ap_keepPayload]

def hitCode (d : Q B) (c x k z r : Q B) :=
  let go := ifZero r (receive d c x k z) (send d c x k z)
  ifZero c go (ifZero z (numeral B 1) go)

theorem ap_hitCode (d : Code.E) (c x k z r : Code.E) (s : Q B) :
    one (Graded.Wide.hitCode d c x k z r) s =
      hitCode (one d s) (one c s) (one x s) (one k s) (one z s) (one r s) := by
  simp only [Graded.Wide.hitCode,hitCode,ap_zero,ap_receive,ap_send,ap_gblock]

def wireCode (g : Nat) (d : Q B) (x k w z r a : Q B) :=
  let u := one Code.pred w
  let data := encode z (encode r x)
  let sendHit (j : Q B) := hitCode d (two Code.remainder j (numeral B (g+1))) x k z r
  ifZero a (ret (makeGuard d (gapCode z) (neg r) x) k)
    (ifZero w (sendHit (one Code.pred a))
      (ifEq a (numeral B 1) (ret (protect d (make 5 (encode u (encode u data)))) k)
        (ifEq a (numeral B 2) (ret (protect d (make 6 (encode u data))) k)
          (sendHit (diff a (numeral B 3))))))

theorem ap_wireCode (g : Nat) (d : Code.E) (x k w z r a : Code.E) (s : Q B) :
    one (Graded.Wide.wireCode g d x k w z r a) s =
      wireCode g (one d s) (one x s) (one k s) (one w s) (one z s) (one r s) (one a s) := by
  simp only [Graded.Wide.wireCode,wireCode,ap_two,ap_zero,ap_const,ap_one,ap_pair,ap_ret,ap_makeGuard,
    ap_gapCode,ap_neg,ap_eq,ap_hitCode,ap_protect,ap_make,ap_sub]

def launchCode (d : Q B) (x k a : Q B) :=
  let initial := prepend (protect d (numeral B (Graded.Code.box .dot))) (numeral B (Graded.Code.pool []))
  ret x (put 1 (encode a initial) (put 9 (numeral B 0) k))

theorem ap_launchCode (d : Code.E) (x k a : Code.E) (s : Q B) :
    one (Graded.Wide.launchCode d x k a) s =
      launchCode (one d s) (one x s) (one k s) (one a s) := by
  simp only [Graded.Wide.launchCode,launchCode,ap_prepend,ap_protect,ap_const,ap_ret,ap_push,ap_pair]

def continueCode (d : Q B) (x k u : Q B) :=
  ret x (put 1 u (put 3 (protect d x) k))

theorem ap_continueCode (d : Code.E) (x k u : Code.E) (s : Q B) :
    one (Graded.Wide.continueCode d x k u) s =
      continueCode (one d s) (one x s) (one k s) (one u s) := by
  simp only [Graded.Wide.continueCode,continueCode,ap_ret,ap_push,ap_protect]

def openCode (d : Q B) (x k : Q B) := ret (protect d x) (put 4 (numeral B 0) k)

theorem ap_openCode (d : Code.E) (x k : Code.E) (s : Q B) :
    one (Graded.Wide.openCode d x k) s =
      openCode (one d s) (one x s) (one k s) := by
  simp only [Graded.Wide.openCode,openCode,ap_ret,ap_protect,ap_push,ap_const]

def loopCode (d : Q B) (x k u : Q B) :=
  ifZero (first u) (ret x k)
    (ret x (put 3 (protect d (second u)) (put 8 (encode (one Code.pred (first u)) (second u)) k)))

theorem ap_loopCode (d : Code.E) (x k u : Code.E) (s : Q B) :
    one (Graded.Wide.loopCode d x k u) s =
      loopCode (one d s) (one x s) (one k s) (one u s) := by
  simp only [Graded.Wide.loopCode,loopCode,ap_zero,ap_left,ap_ret,ap_push,ap_protect,ap_right,ap_pair,ap_one]

def askCode (d : Q B) (k f a : Q B) :=
  ret (protect d (make 7 (encode a (numeral B 1))))
    (put 3 (protect d f) (put 9 (numeral B 0) k))

theorem ap_askCode (d : Code.E) (k f a : Code.E) (s : Q B) :
    one (Graded.Wide.askCode d k f a) s =
      askCode (one d s) (one k s) (one f s) (one a s) := by
  simp only [Graded.Wide.askCode,askCode,ap_ret,ap_protect,ap_make,ap_pair,ap_const,ap_push]

def dispatch (g : Nat) (d : Q B) (x k op a : Q B) :=
  let t := first op
  let u := second op
  ifEq t (numeral B 0) (launchCode d x k a)
    (ifEq t (numeral B 1) (buildCode d x k a (first u) (second u))
    (ifEq t (numeral B 2) (continueCode d x k u)
    (ifEq t (numeral B 3) (callCode d x k u)
    (ifEq t (numeral B 4) (openingCode d x k)
    (ifEq t (numeral B 5) (openCode d x k)
    (ifEq t (numeral B 6) (transportCode x k u)
    (ifEq t (numeral B 7) (wireCode g d x k (first u) (first (second u)) (second (second u)) a)
    (ifEq t (numeral B 8) (loopCode d x k u)
    (ifEq t (numeral B 9) (observeCode d x k)
      (askCode d k u a))))))))))

theorem ap_dispatch (g : Nat) (d : Code.E) (x k op a : Code.E) (s : Q B) :
    one (Graded.Wide.dispatch g d x k op a) s =
      dispatch g (one d s) (one x s) (one k s) (one op s) (one a s) := by
  simp only [Graded.Wide.dispatch,dispatch,ap_left,ap_right,ap_eq,ap_const,ap_launchCode,ap_buildCode,ap_continueCode,ap_callCode,ap_openingCode,ap_openCode,ap_transportCode,ap_wireCode,ap_loopCode,ap_observeCode,ap_askCode]

end
end Aperture.Names.Mixed.Numerics.Pane.Machine
