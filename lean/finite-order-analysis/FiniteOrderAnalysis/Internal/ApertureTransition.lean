import FiniteOrderAnalysis.Internal.ApertureWireCode
namespace Aperture.Code
open Bridge Batch KB

def launchCode (d : Nat) (x k a : E) :=
  let initial := prepend (protect d (constant (box .dot))) (constant (pool []))
  ret x (push 1 (pair a initial) (push 9 (constant 0) k))

def continueCode (d : Nat) (x k u : E) :=
  ret x (push 1 u (push 3 (protect d x) k))

def transportCode (x k u : E) :=
  ret (makeGuard (left u) (left (right u)) (right (right u)) x) k

def openCode (d : Nat) (x k : E) := ret (protect d x) (push 4 (constant 0) k)

def loopCode (d : Nat) (x k u : E) :=
  chooseZero (left u) (ret x k)
    (ret x (push 3 (protect d (right u)) (push 8 (pair (one pred (left u)) (right u)) k)))

def askCode (d : Nat) (k f a : E) :=
  ret (protect d (make 7 (pair a (constant 1))))
    (push 3 (protect d f) (push 9 (constant 0) k))

def dispatch (d : Nat) (x k op a : E) :=
  let t := left op
  let u := right op
  eqIf t (constant 0) (launchCode d x k a)
    (eqIf t (constant 1) (buildCode d x k a (left u) (right u))
    (eqIf t (constant 2) (continueCode d x k u)
    (eqIf t (constant 3) (callCode d x k u)
    (eqIf t (constant 4) (openingCode d x k)
    (eqIf t (constant 5) (openCode d x k)
    (eqIf t (constant 6) (transportCode x k u)
    (eqIf t (constant 7) (wireCode d x k (left u) (left (right u)) (right (right u)) a)
    (eqIf t (constant 8) (loopCode d x k u)
    (eqIf t (constant 9) (observeCode d x k)
      (askCode d k u a))))))))))

theorem transportExact {x k u : E} {s v ks h m r} (hx : unary x s = box v)
    (hk : unary k s = stack ks) (hu : unary u s = encode h (encode (link m) (bit r))) :
    unary (transportCode x k u) s = state (.run (.guard h m r v) ks) + 1 := by
  have hm : unary (left (right u)) s = link m := by simp only [clock_code,hu]
  have hr : unary (right (right u)) s = bit r := by simp only [clock_code,hu]
  rw [transportCode,retEq,guardExact hm hr hx,hk,leftEq,hu,decoded,state]

theorem launchExact (d : Nat) {x k : E} {s v ks} (hx : unary x s = box v)
    (hk : unary k s = stack ks) (a : E) :
    unary (launchCode d x k a) s =
      state (step (clock d) v ks (unary a s) .launch) + 1 := by
  have e := prependExact (protectExact (constEq (box .dot) s) d) (constEq (pool []) s)
  simp only [launchCode,clock_code,e,hx,hk,state,step,clock]; rfl

theorem dispatchExact (d : Nat) {x k op : E} {s v ks o} (hx : unary x s = box v)
    (hk : unary k s = stack ks) (ho : unary op s = instr o) (a : E) :
    unary (dispatch d x k op a) s =
      state (step (clock d) v ks (unary a s) o) + 1 := by
  cases o <;> simp (config := { decide := true }) only
    [dispatch,ifEq,leftEq,ho,instr,decoded,constEq,ite_true,ite_false]
  · exact launchExact d hx hk a
  · apply buildExact d hx hk <;> simp only [clock_code,ho]
  · simp only [continueCode,clock_code,hx,hk,ho,state,step,wrap,box]; rfl
  · apply callExact d _ hx hk
    simp only [clock_code,ho]
  · exact openingExact d _ hx hk
  · simp only [openCode,clock_code,hx,hk,state,step,wrap,box]; rfl
  · apply transportExact hx hk
    simp only [clock_code,ho]
  · apply wireExact d hx hk <;> simp only [clock_code,ho]
  · rename_i n g
    cases n <;> simp only [loopCode,clock_code,hx,hk,ho,state,step,wrap,box]
    rfl
  · exact observeExact d _ hx hk
  · simp only [askCode,clock_code,hk,ho,state,step,wrap,box,bit]; rfl

def machine (d : Nat) : PR 1 :=
  let input : E := .proj 0
  let q := left input
  let a := right input
  let ops := right q
  chooseZero ops (constant 0) (dispatch d (left q) (tl ops) (hd ops) a)

def transitionCode (d : Nat) : PR 2 := one (machine d) (pair (.proj 0) (.proj 1))

theorem machineEq (d q a : Nat) :
    test (transitionCode d) q a = unary (machine d) (encode q a) := by
  unfold test transitionCode
  rw [runOne,runPair]
  rfl

def transition (d : Nat) : Transition d where
  state := state
  code := transitionCode d
  blocked a := by
    rw [machineEq,machine]
    simp only [clock_code,state,decode]
  done x a := by
    rw [machineEq,machine]
    simp only [clock_code,state,stack,List.map_nil,pack]
  move x k op a := by
    rw [machineEq,machine]
    simp only [zeroEq,constEq,rightEq,leftEq,varEq,decoded,state,stackCons,
      Nat.succ_ne_zero,ite_false]
    have arg : unary (right (.proj 0)) (encode (encode (box x) (stack (op::k))) a) = a :=
      by simp only [clock_code]
    exact (dispatchExact d (x := left (left (.proj 0)))
      (k := tl (right (left (.proj 0)))) (op := hd (right (left (.proj 0))))
      (v := x) (ks := k) (o := op) (s := encode (encode (box x) (stack (op::k))) a)
      (by simp only [clock_code]) (by simp only [clock_code]) (by simp only [clock_code])
      (right (.proj 0))) |>.trans (by rw [arg]; rfl)

#print axioms transition
end Aperture.Code
