import GradedClocks.Internal.ApertureGradedStateCode

namespace Aperture.Graded.Code
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code hiding base flags link liftCode liftExact gapCode gapExact testFlag lookup
  liftedLookup lookupExact getCode getExact Transition legalLoop legalCode legalCodeExact

def guardedCall (x k data : E) :=
  let n := left data
  let h := one pred n
  let m := left (right data)
  let r := left (right (right data))
  let g := right (right (right data))
  chooseZero n block
    (ret (makeGuard h m (neg r) x)
      (push 3 g (push 6 (pair h (pair m r)) k)))

def closureCall (x k data : E) :=
  ret x (push 1 (pair (left data) (prepend x (right data))) k)

def arrowCall (d : Nat) (x k data : E) :=
  let u := left data
  let v := left (right data)
  let z := left (right (right data))
  let r := left (right (right (right data)))
  let g := right (right (right (right data)))
  ret x (push 7 (pair u (pair z (neg r)))
    (push 3 (protect d g) (push 7 (pair v (pair z r)) k)))

def signal (x : E) :=
  let info := consCode (constant 0) (pair (constant 0) (make 2 x))
  make 3 info info

def callCode (d : Nat) (x k f : E) :=
  let t := tag f
  let u := args f
  eqIf t (constant 9) (guardedCall x k u)
    (eqIf t (constant 4) (closureCall x k u)
      (eqIf t (constant 5) (arrowCall d x k u)
        (chooseZero t (ret (protect d (signal x)) k)
          (eqIf t (constant 7) (ret (protect d (make 8 (pair (left u) x))) k)
            (eqIf t (constant 8) (ret x (push 8 u k)) block)))))

theorem guardedCallEq {x k data : E} {s v ks n m r g}
    (hx : unary x s = box v) (hk : unary k s = stack ks)
    (hd : unary data s = encode n (encode (link m) (encode (bit r) (box g)))) (gMax d a : Nat) :
    unary (guardedCall x k data) s =
      state (step (clock gMax d) v ks a (.call (.guard n m r g))) + 1 := by
  have hm : unary (left (right data)) s = link m := by simp only [clock_code,hd]
  have hr : unary (neg (left (right (right data)))) s = bit (!r) := by
    simp only [clock_code,hd]
  unfold guardedCall
  rw [zeroEq,retEq,guardRun hm hr]
  cases n <;> simp only [clock_code,hd,hx,hk,step,state,frameGuard] <;> rfl

theorem closureCallEq {x k data : E} {s v ks p vs}
    (hx : unary x s = box v) (hk : unary k s = stack ks)
    (hd : unary data s = encode p (pool vs)) :
    unary (closureCall x k data) s =
      state (.run v (.build p (v::vs) :: ks)) + 1 := by
  have hl : unary (right data) s = pool vs := by simp only [clock_code,hd]
  simp only [closureCall,clock_code,hd,hx,hk,prependExact hx hl,state]

theorem callExact (gMax d a : Nat) {x k f : E} {s v ks g}
    (hx : unary x s = box v) (hk : unary k s = stack ks) (hf : unary f s = box g) :
    unary (callCode d x k f) s = state (step (clock gMax d) v ks a (.call g)) + 1 := by
  unfold callCode
  cases g with
  | guard n m r u =>
    have hd : unary (args f) s = encode n (encode (link m) (encode (bit r) (box u))) := by
      simp only [args,clock_code,hf,box]
    rw [ifEq,ite_eq_left (by simp only [tag,clock_code,hf,box])]
    exact guardedCallEq hx hk hd _ _ _
  | clos p vs =>
    have hd : unary (args f) s = encode p (pool vs) := by
      simp only [args,clock_code,hf,box,pool]
    simp (config := { decide := true }) only [ifEq,tag,leftEq,hf,box,fields,
      decoded,constEq,ite_true,ite_false]
    exact closureCallEq hx hk hd
  | _ =>
    simp (config := { decide := true }) only [tag,args,clock_code,arrowCall,signal,hx,hk,hf,
      step,state,wrap,box,summary] <;> rfl

#print axioms callExact

def openingCode (d : Nat) (x k : E) :=
  let t := tag x
  let u := args x
  let n := left u
  let data := right u
  let z := left data
  let r := left (right data)
  let g := right (right data)
  eqIf t (constant 9)
    (chooseZero n block (ret g (push 4 (constant 0)
      (push 6 (pair (one pred n) (pair (liftCode (constant 0) z) r)) k))))
    (eqIf t (constant 4)
      (ret x (push 1 (pair n (movePool d data)) k))
      (eqIf t (constant 6)
        (ret (protect d g) (push 4 (constant 0) (push 7 (pair n (pair (inc z) r)) k)))
        (eqIf t (constant 7)
          (chooseZero data block (ret (protect d (make 7 (pair n (constant 0)))) k))
          block)))

theorem openingExact (gMax d a : Nat) {x k : E} {s v ks}
    (hx : unary x s = box v) (hk : unary k s = stack ks) :
    unary (openingCode d x k) s = state (step (clock gMax d) v ks a .opening) + 1 := by
  unfold openingCode
  cases v with
  | guard n m r g =>
    have hm : unary (left (right (right (left x)))) s = link m := by simp only [clock_code,hx,box]
    cases n <;> simp only [clock_code,tag,args,hx,hk,box,freeLift hm,step,state] <;> rfl
  | clos p l =>
    have h : unary (right (right (left x))) s = pool l := by simp only [clock_code,hx,box,pool]
    simp (config := { decide := true }) only [clock_code,tag,args,hx,hk,box,
      moveExact d h,step,state,pool,clock]
  | num n b =>
    cases b <;> simp (config := { decide := true }) only [clock_code,tag,args,hx,hk,box,
      step,state,wrap,bit] <;> rfl
  | _ =>
    simp (config := { decide := true }) only [clock_code,tag,args,hx,hk,box,
      step,state,wrap] <;> rfl

def observeCode (d : Nat) (x k : E) :=
  let u := right (protect d x)
  let f := right (tl u)
  chooseZero u block (chooseZero (hd u) (chooseZero (left (tl u))
    (eqIf (tag f) (constant 1) (ret x (constant 0))
      (eqIf (tag f) (constant 2) (ret x (push 10 (args f) k)) block))
    block) block)

theorem observedCache (d : Nat) {x : E} {s v} (hx : unary x s = box v) :
    unary (right (protect d x)) s = cache (atom (wrap d v)) := by
  rw [rightEq,protectExact hx,cacheExact]

theorem observeExact (gMax d a : Nat) {x k : E} {s v ks}
    (hx : unary x s = box v) (hk : unary k s = stack ks) :
    unary (observeCode d x k) s = state (step (clock gMax d) v ks a .observe) + 1 := by
  unfold observeCode
  simp only [zeroEq,ifEq,retEq,pushEq,tag,args,hdEq,tlEq,observedCache d hx,
    leftEq,rightEq,block,constEq,hx,hk,step,show (clock gMax d).d = d from rfl]
  cases atom (wrap d v) with
  | none => rfl
  | some t =>
    obtain ⟨_|_,_|i,g⟩ := t
    all_goals simp only [cache,summary,clock_code] <;> try rfl
    cases g <;> simp (config := { decide := true }) only [clock_code,box,state] <;> rfl

#print axioms openingExact
#print axioms observeExact
end Aperture.Graded.Code
