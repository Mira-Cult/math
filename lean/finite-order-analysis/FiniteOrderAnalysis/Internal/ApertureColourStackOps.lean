import FiniteOrderAnalysis.Internal.ApertureColourFrameOps

/-! Expressions on model numbers: stack, read, bind, call and observation. -/
namespace Aperture.Names.Mixed.Numerics.SharedColours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

def ret (x k : Q B) := S (encode x k)

theorem ap_ret (x k : Code.E) (s : Q B) :
    one (Graded.Code.ret x k) s =
      ret (one x s) (one k s) := by
  simp only [Graded.Code.ret,ret,ap_inc,ap_pair]

def put (tag : Nat) (data k : Q B) := push (encode (numeral B tag) data) k

theorem ap_push (tag : Nat) (data k : Code.E) (s : Q B) :
    one (Graded.Code.push tag data k) s =
      put tag (one data s) (one k s) := by
  simp only [Graded.Code.push,put,ap_cons,ap_pair,ap_const]

def tag (v : Q B) := first (first v)

theorem ap_tag (v : Code.E) (s : Q B) :
    one (Graded.Code.tag v) s =
      tag (one v s) := by
  simp only [Graded.Code.tag,tag,ap_left]

def args (v : Q B) := second (first v)

theorem ap_args (v : Code.E) (s : Q B) :
    one (Graded.Code.args v) s =
      args (one v s) := by
  simp only [Graded.Code.args,args,ap_right,ap_left]

def readPool (l i k : Q B) :=
  ifLt i (first l) (ret (item (second l) i) k) (numeral B 1)

theorem ap_readPool (l i k : Code.E) (s : Q B) :
    one (Graded.Code.readPool l i k) s =
      readPool (one l s) (one i s) (one k s) := by
  simp only [Graded.Code.readPool,readPool,ap_lt,ap_left,ap_ret,ap_entry,ap_right,ap_gblock]

def buildCode (d : Nat) (x k a p l : Q B) :=
  let q := one Code.pred p
  let t := two Code.remainder a (numeral B 5)
  ifZero p (readPool l (two Code.remainder a (first l)) k)
    (ifZero t (readPool l (two Code.remainder (one Code.fifth a) (first l)) k)
      (ifEq t (numeral B 1) (ret (protect d (make 4 (encode q l))) k)
       (ifEq t (numeral B 2) (ret x (put 1 (encode q l) (put 2 (encode q l) k)))
        (ifEq t (numeral B 3)
          (ret x (put 1 (encode q l) (put 5 (numeral B 0)
            (put 7 (encode (numeral B d) (encode (numeral B 0) (numeral B 0))) k))))
          (ret x (put 1 (encode q l) (put 5 (numeral B 0)
            (put 6 (encode (numeral B d) (encode (numeral B (Graded.Code.link (Graded.gap 1))) (numeral B 1))) k))))))))

theorem ap_buildCode (d : Nat) (x k a p l : Code.E) (s : Q B) :
    one (Graded.Code.buildCode d x k a p l) s =
      buildCode d (one x s) (one k s) (one a s) (one p s) (one l s) := by
  simp only [Graded.Code.buildCode,buildCode,ap_one,ap_two,ap_const,ap_zero,ap_readPool,ap_left,ap_eq,ap_ret,ap_protect,ap_make,ap_pair,ap_push]

def guardedCall (x k data : Q B) :=
  let n := first data
  let h := one Code.pred n
  let m := first (second data)
  let r := first (second (second data))
  let g := second (second (second data))
  ifZero n (numeral B 1)
    (ret (makeGuard h m (neg r) x)
      (put 3 g (put 6 (encode h (encode m r)) k)))

theorem ap_guardedCall (x k data : Code.E) (s : Q B) :
    one (Graded.Code.guardedCall x k data) s =
      guardedCall (one x s) (one k s) (one data s) := by
  simp only [Graded.Code.guardedCall,guardedCall,ap_left,ap_one,ap_right,ap_zero,ap_gblock,ap_ret,ap_makeGuard,ap_neg,ap_push,ap_pair]

def closureCall (x k data : Q B) :=
  ret x (put 1 (encode (first data) (prepend x (second data))) k)

theorem ap_closureCall (x k data : Code.E) (s : Q B) :
    one (Graded.Code.closureCall x k data) s =
      closureCall (one x s) (one k s) (one data s) := by
  simp only [Graded.Code.closureCall,closureCall,ap_ret,ap_push,ap_pair,ap_left,ap_prepend,ap_right]

def arrowCall (d : Nat) (x k data : Q B) :=
  let u := first data
  let v := first (second data)
  let z := first (second (second data))
  let r := first (second (second (second data)))
  let g := second (second (second (second data)))
  ret x (put 7 (encode u (encode z (neg r)))
    (put 3 (protect d g) (put 7 (encode v (encode z r)) k)))

theorem ap_arrowCall (d : Nat) (x k data : Code.E) (s : Q B) :
    one (Graded.Code.arrowCall d x k data) s =
      arrowCall d (one x s) (one k s) (one data s) := by
  simp only [Graded.Code.arrowCall,arrowCall,ap_left,ap_right,ap_ret,ap_push,ap_pair,ap_neg,ap_protect]

def signal (x : Q B) :=
  let info := push (numeral B 0) (encode (numeral B 0) (make 2 x))
  make 3 info info

theorem ap_signal (x : Code.E) (s : Q B) :
    one (Graded.Code.signal x) s =
      signal (one x s) := by
  simp only [Graded.Code.signal,signal,ap_cons,ap_const,ap_pair,ap_make]

def callCode (d : Nat) (x k f : Q B) :=
  let t := tag f
  let u := args f
  ifEq t (numeral B 9) (guardedCall x k u)
    (ifEq t (numeral B 4) (closureCall x k u)
      (ifEq t (numeral B 5) (arrowCall d x k u)
        (ifZero t (ret (protect d (signal x)) k)
          (ifEq t (numeral B 7) (ret (protect d (make 8 (encode (first u) x))) k)
            (ifEq t (numeral B 8) (ret x (put 8 u k)) (numeral B 1))))))

theorem ap_callCode (d : Nat) (x k f : Code.E) (s : Q B) :
    one (Graded.Code.callCode d x k f) s =
      callCode d (one x s) (one k s) (one f s) := by
  simp only [Graded.Code.callCode,callCode,ap_tag,ap_args,ap_eq,ap_const,ap_guardedCall,ap_closureCall,ap_arrowCall,ap_zero,ap_ret,ap_protect,ap_signal,ap_make,ap_pair,ap_left,ap_push,ap_gblock]

def openingCode (d : Nat) (x k : Q B) :=
  let t := tag x
  let u := args x
  let n := first u
  let data := second u
  let z := first data
  let r := first (second data)
  let g := second (second data)
  ifEq t (numeral B 9)
    (ifZero n (numeral B 1) (ret g (put 4 (numeral B 0)
      (put 6 (encode (one Code.pred n) (encode (liftCode (numeral B 0) z) r)) k))))
    (ifEq t (numeral B 4)
      (ret x (put 1 (encode n (movePool d data)) k))
      (ifEq t (numeral B 6)
        (ret (protect d g) (put 4 (numeral B 0) (put 7 (encode n (encode (S z) r)) k)))
        (ifEq t (numeral B 7)
          (ifZero data (numeral B 1) (ret (protect d (make 7 (encode n (numeral B 0)))) k))
          (numeral B 1))))

theorem ap_openingCode (d : Nat) (x k : Code.E) (s : Q B) :
    one (Graded.Code.openingCode d x k) s =
      openingCode d (one x s) (one k s) := by
  simp only [Graded.Code.openingCode,openingCode,ap_tag,ap_args,ap_left,ap_right,ap_eq,ap_const,ap_zero,ap_gblock,ap_ret,ap_push,ap_pair,ap_one,ap_liftCode,ap_movePool,ap_protect,ap_inc,ap_make]

def observeCode (d : Nat) (x k : Q B) :=
  let u := second (protect d x)
  let f := second (tail u)
  ifZero u (numeral B 1) (ifZero (head u) (ifZero (first (tail u))
    (ifEq (tag f) (numeral B 1) (ret x (numeral B 0))
      (ifEq (tag f) (numeral B 2) (ret x (put 10 (args f) k)) (numeral B 1)))
    (numeral B 1)) (numeral B 1))

theorem ap_observeCode (d : Nat) (x k : Code.E) (s : Q B) :
    one (Graded.Code.observeCode d x k) s =
      observeCode d (one x s) (one k s) := by
  simp only [Graded.Code.observeCode,observeCode,ap_right,ap_protect,ap_tl,ap_zero,ap_gblock,ap_hd,ap_left,ap_eq,ap_tag,ap_const,ap_ret,ap_push,ap_args]

end
end Aperture.Names.Mixed.Numerics.SharedColours.Machine
