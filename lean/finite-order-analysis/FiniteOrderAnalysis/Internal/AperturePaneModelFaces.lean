import FiniteOrderAnalysis.Internal.AperturePaneModelMap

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

def buildCode (d : Q B) (x k a p l : Q B) :=
  let q := one Code.pred p
  let t := two Code.remainder a (numeral B 5)
  ifZero p (readPool l (two Code.remainder a (first l)) k)
    (ifZero t (readPool l (two Code.remainder (one Code.fifth a) (first l)) k)
      (ifEq t (numeral B 1) (ret (protect d (make 4 (encode q l))) k)
       (ifEq t (numeral B 2) (ret x (put 1 (encode q l) (put 2 (encode q l) k)))
        (ifEq t (numeral B 3)
          (ret x (put 1 (encode q l) (put 5 (numeral B 0)
            (put 7 (encode d (encode (numeral B 0) (numeral B 0))) k))))
          (ret x (put 1 (encode q l) (put 5 (numeral B 0)
            (put 6 (encode d (encode (numeral B (Graded.Code.link (Graded.gap 1))) (numeral B 1))) k))))))))

theorem ap_buildCode (d : Code.E) (x k a p l : Code.E) (s : Q B) :
    one (Graded.Wide.buildCode d x k a p l) s =
      buildCode (one d s) (one x s) (one k s) (one a s) (one p s) (one l s) := by
  simp only [Graded.Wide.buildCode,buildCode,ap_one,ap_two,ap_const,ap_zero,ap_readPool,ap_left,ap_eq,ap_ret,ap_protect,ap_make,ap_pair,ap_push]

def arrowCall (d : Q B) (x k data : Q B) :=
  let u := first data
  let v := first (second data)
  let z := first (second (second data))
  let r := first (second (second (second data)))
  let g := second (second (second (second data)))
  ret x (put 7 (encode u (encode z (neg r)))
    (put 3 (protect d g) (put 7 (encode v (encode z r)) k)))

theorem ap_arrowCall (d : Code.E) (x k data : Code.E) (s : Q B) :
    one (Graded.Wide.arrowCall d x k data) s =
      arrowCall (one d s) (one x s) (one k s) (one data s) := by
  simp only [Graded.Wide.arrowCall,arrowCall,ap_left,ap_right,ap_ret,ap_push,ap_pair,ap_neg,ap_protect]

def callCode (d : Q B) (x k f : Q B) :=
  let t := BasalColours.Machine.tag f
  let u := args f
  ifEq t (numeral B 9) (guardedCall x k u)
    (ifEq t (numeral B 4) (closureCall x k u)
      (ifEq t (numeral B 5) (arrowCall d x k u)
        (ifZero t (ret (protect d (signal x)) k)
          (ifEq t (numeral B 7) (ret (protect d (make 8 (encode (first u) x))) k)
            (ifEq t (numeral B 8) (ret x (put 8 u k)) (numeral B 1))))))

theorem ap_callCode (d : Code.E) (x k f : Code.E) (s : Q B) :
    one (Graded.Wide.callCode d x k f) s =
      callCode (one d s) (one x s) (one k s) (one f s) := by
  simp only [Graded.Wide.callCode,callCode,ap_tag,ap_args,ap_eq,ap_const,ap_guardedCall,ap_closureCall,ap_arrowCall,ap_zero,ap_ret,ap_protect,ap_signal,ap_make,ap_pair,ap_left,ap_push,ap_gblock]

def openingCode (d : Q B) (x k : Q B) :=
  let t := BasalColours.Machine.tag x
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

theorem ap_openingCode (d : Code.E) (x k : Code.E) (s : Q B) :
    one (Graded.Wide.openingCode d x k) s =
      openingCode (one d s) (one x s) (one k s) := by
  simp only [Graded.Wide.openingCode,openingCode,ap_tag,ap_args,ap_left,ap_right,ap_eq,ap_const,ap_zero,ap_gblock,ap_ret,ap_push,ap_pair,ap_one,ap_liftCode,ap_movePool,ap_protect,ap_inc,ap_make]

def observeCode (d : Q B) (x k : Q B) :=
  let u := second (protect d x)
  let f := second (tail u)
  ifZero u (numeral B 1) (ifZero (head u) (ifZero (first (tail u))
    (ifEq (BasalColours.Machine.tag f) (numeral B 1) (ret x (numeral B 0))
      (ifEq (BasalColours.Machine.tag f) (numeral B 2) (ret x (put 10 (args f) k)) (numeral B 1)))
    (numeral B 1)) (numeral B 1))

theorem ap_observeCode (d : Code.E) (x k : Code.E) (s : Q B) :
    one (Graded.Wide.observeCode d x k) s =
      observeCode (one d s) (one x s) (one k s) := by
  simp only [Graded.Wide.observeCode,observeCode,ap_right,ap_protect,ap_tl,ap_zero,ap_gblock,ap_hd,ap_left,ap_eq,ap_tag,ap_const,ap_ret,ap_push,ap_args]

end
end Aperture.Names.Mixed.Numerics.Pane.Machine
