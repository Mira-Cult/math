import FiniteOrderAnalysis.Internal.ApertureFaces
namespace Aperture.Code
open Bridge Batch KB

def shiftLink (z : E) := pair (constant 0) (pair z (constant 0))
def pin (c : Bool) (z : E) := if c then liftCode true (shiftLink (one pred z)) else shiftLink z
def pinAt (c : Bool) (j : Nat) := if c then Link.lift true (.shift (j-1)) else Link.shift j

theorem shiftLinkEq (z : E) (s) : unary (shiftLink z) s = link (.shift (unary z s)) := by
  simp only [shiftLink,clock_code,link,flags,base,pack,List.length_nil]

theorem pinEq (c : Bool) (z : E) (s) : unary (pin c z) s = link (pinAt c (unary z s)) := by
  cases c
  · exact shiftLinkEq z s
  · have h := liftExact true (shiftLinkEq (one pred z) s)
    rw [predEq] at h
    exact h

def send (d : Nat) (c : Bool) (x k z : E) :=
  let g := makeGuard (constant d) (pin c z) (constant 1) x
  let data := consCode (constant (bit c)) (pair z g)
  ret (protect d (make 3 data data)) k

theorem sendEq (d : Nat) (c : Bool) {x k : E} {s v ks}
    (hx : unary x s = box v) (hk : unary k s = stack ks) (z : E) :
    unary (send d c x k z) s = state (.run (wrap d (.tag c (unary z s)
      (.guard d (pinAt c (unary z s)) true v))) ks) + 1 := by
  have g := guardExact (pinEq c z s) (b := true) (constEq 1 s) hx (constant d)
  simp only [send,clock_code,g,hk,state,wrap,box,summary]
  rfl

def keepPayload (d : Nat) (c : Bool) (z k u : E) :=
  eqIf (tag u) (constant 1) block
    (eqIf (tag u) (constant 2) block
      (ret (makeGuard (constant d) (pin c z) (constant 0) u) k))

theorem keepEq (d : Nat) (c : Bool) {k u : E} {s ks v}
    (hk : unary k s = stack ks) (hu : unary u s = box v) (z : E) :
    unary (keepPayload d c z k u) s =
      state (if saved v then .run (.guard d (pinAt c (unary z s)) false v) ks
        else .blocked) + 1 := by
  have g := guardExact (pinEq c z s) (b := false) (constEq 0 s) hu (constant d)
  cases v <;> simp (config := { decide := true }) only
    [keepPayload,tag,clock_code,g,hu,hk,box,saved,state]

def receive (d : Nat) (c : Bool) (x k z : E) :=
  let a := right (protect d x)
  chooseZero a block (eqIf (hd a) (constant (bit c))
    (eqIf (left (tl a)) z (keepPayload d c z k (right (tl a))) block) block)

def receiveAt (d : Nat) (c : Bool) (v : V) (ks : List Instr) (j : Nat) : State Nat Nat :=
  match atom (wrap d v) with
  | some (b,i,u) => if b == c && i == j then
      if saved u then .run (.guard d (pinAt c j) false u) ks else .blocked
    else .blocked
  | none => .blocked

theorem receiveEq (d : Nat) (c : Bool) {x k : E} {s v ks}
    (hx : unary x s = box v) (hk : unary k s = stack ks) (z : E) :
    unary (receive d c x k z) s = state (receiveAt d c v ks (unary z s)) + 1 := by
  simp only [receive,zeroEq,ifEq,hdEq,leftEq,tlEq,observedCache d hx,block,constEq,receiveAt]
  cases h : atom (wrap d v) with
  | none => rfl
  | some a =>
    obtain ⟨b,i,u⟩ := a
    have hu : unary (right (tl (right (protect d x)))) s = box u := by
      rw [rightEq,tlEq,observedCache d hx,h,cache,summary,Nat.add_sub_cancel,decoded,decoded]
    rw [keepEq d c hk hu]
    have bits : bit b = bit c ↔ b = c := by cases b <;> cases c <;> decide
    simp [cache,summary,decoded,bits]
    by_cases e : b = c <;> simp [e,state]
    split <;> rfl

def hitCode (d : Nat) (c : Bool) (x k z r : E) :=
  let go := chooseZero r (receive d c x k z) (send d c x k z)
  if c then chooseZero z block go else go

theorem hitExact (d : Nat) (c : Bool) {x k r : E} {s v ks b}
    (hx : unary x s = box v) (hk : unary k s = stack ks) (hr : unary r s = bit b) (z : E) :
    unary (hitCode d c x k z r) s = state (hit d (unary z s) b c v ks) + 1 := by
  cases c <;> cases b <;>
    simp only [hitCode,zeroEq,hr,receiveEq d _ hx hk,sendEq d _ hx hk,bit,hit,receiveAt,pinAt,
      Bool.false_eq_true,ite_false,ite_true,Bool.false_and,Bool.true_and,beq_iff_eq]
  all_goals by_cases e : unary z s = 0 <;> (try simp only [e,ite_true,ite_false]) <;> try rfl
  all_goals split <;> simp_all

#print axioms hitExact

def wireCode (d : Nat) (x k w z r a : E) :=
  let j := two remainder a (chooseZero w (constant 3) (constant 5))
  let u := one pred w
  let data := pair z (pair r x)
  chooseZero j (ret (makeGuard (constant d) (gapCode z) (neg r) x) k)
    (eqIf j (constant 1) (hitCode d false x k z r)
      (eqIf j (constant 2) (hitCode d true x k z r)
        (eqIf j (constant 3) (ret (protect d (make 5 (pair u (pair u data)))) k)
          (ret (protect d (make 6 (pair u data))) k))))

theorem wireExact (d : Nat) {x k w z r : E} {s v ks h i b}
    (hx : unary x s = box v) (hk : unary k s = stack ks)
    (hw : unary w s = h) (hz : unary z s = i) (hr : unary r s = bit b) (a : E) :
    unary (wireCode d x k w z r a) s =
      state (step (clock d) v ks (unary a s) (.wire h i b)) + 1 := by
  have rev : unary (neg r) s = bit (!b) := by rw [negEq,hr,negBit]
  have blank := guardExact (gapExact z s) rev hx (constant d)
  simp only [wireCode,clock_code,blank,hitExact d false hx hk hr,hitExact d true hx hk hr,
    hx,hk,hw,hz,hr,runRem]
  rw [step]
  simp only [clock]
  generalize unary a s % (if h = 0 then 3 else 5) = j
  match j with
  | 0 | 1 | 2 | 3 | _+4 =>
    simp (config := { decide := true }) only [ite_true,ite_false,state,wrap,box] <;> try rfl

#print axioms wireExact
end Aperture.Code
