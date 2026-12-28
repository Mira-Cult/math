import GradedClocks.Internal.ApertureGradedFaces

namespace Aperture.Graded.Code
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code hiding base flags link liftCode liftExact gapCode gapExact testFlag lookup
  liftedLookup lookupExact getCode getExact Transition legalLoop legalCode legalCodeExact

def shiftLink (z : E) := pair (constant 0) (pair z (constant 0))
def pin (c z : E) := chooseZero c (shiftLink z) (liftCode c (shiftLink (one pred z)))
def pinAt (c j : Nat) :=
  if c != 0 then Link.lift (some (c-1)) (.shift (j-1)) else Link.shift j

theorem shiftLinkEq (z : E) (s) : unary (shiftLink z) s = link (.shift (unary z s)) := by
  simp only [shiftLink,clock_code,link,flags,base,pack,List.length_nil]

theorem pinEq (c z : E) (s) : unary (pin c z) s = link (pinAt (unary c s) (unary z s)) := by
  rw [pin,zeroEq]
  cases hc : unary c s with
  | zero => exact shiftLinkEq z s
  | succ n =>
    have h := liftExact (b := some n) hc (shiftLinkEq (one pred z) s)
    rw [predEq] at h
    exact h

def send (d : Nat) (c : E) (x k z : E) :=
  let g := makeGuard (constant d) (pin c z) (constant 1) x
  let data := consCode c (pair z g)
  ret (protect d (make 3 data data)) k

theorem sendEq (d : Nat) (c : E) {x k : E} {s v ks}
    (hx : unary x s = box v) (hk : unary k s = stack ks) (z : E) :
    unary (send d c x k z) s = state (.run (wrap d (.tag (unary c s) (unary z s)
      (.guard d (pinAt (unary c s) (unary z s)) true v))) ks) + 1 := by
  have g := guardExact (pinEq c z s) (b := true) (constEq 1 s) hx (constant d)
  simp only [send,clock_code,g,hk,state,wrap,box,summary]
  rfl

def keepPayload (d : Nat) (c : E) (z k u : E) :=
  eqIf (tag u) (constant 1) block
    (eqIf (tag u) (constant 2) block
      (ret (makeGuard (constant d) (pin c z) (constant 0) u) k))

theorem keepEq (d : Nat) (c : E) {k u : E} {s ks v}
    (hk : unary k s = stack ks) (hu : unary u s = box v) (z : E) :
    unary (keepPayload d c z k u) s =
      state (if saved v then .run (.guard d (pinAt (unary c s) (unary z s)) false v) ks
        else .blocked) + 1 := by
  have g := guardExact (pinEq c z s) (b := false) (constEq 0 s) hu (constant d)
  cases v <;> simp (config := { decide := true }) only
    [keepPayload,tag,clock_code,g,hu,hk,box,saved,state]

def receive (d : Nat) (c : E) (x k z : E) :=
  let a := right (protect d x)
  chooseZero a block (eqIf (hd a) c
    (eqIf (left (tl a)) z (keepPayload d c z k (right (tl a))) block) block)

def receiveAt (d : Nat) (c : Nat) (v : V) (ks : List Instr) (j : Nat) : State Nat Nat :=
  match atom (wrap d v) with
  | some (b,i,u) => if b == c && i == j then
      if saved u then .run (.guard d (pinAt c j) false u) ks else .blocked
    else .blocked
  | none => .blocked

theorem receiveEq (d : Nat) (c : E) {x k : E} {s v ks}
    (hx : unary x s = box v) (hk : unary k s = stack ks) (z : E) :
    unary (receive d c x k z) s = state (receiveAt d (unary c s) v ks (unary z s)) + 1 := by
  simp only [receive,zeroEq,ifEq,hdEq,leftEq,tlEq,observedCache d hx,block,constEq,receiveAt]
  cases h : atom (wrap d v) with
  | none => rfl
  | some a =>
    obtain ⟨b,i,u⟩ := a
    have hu : unary (right (tl (right (protect d x)))) s = box u := by
      rw [rightEq,tlEq,observedCache d hx,h,cache,summary,Nat.add_sub_cancel,decoded,decoded]
    rw [keepEq d c hk hu]
    simp [cache,summary,decoded]
    by_cases e : b = unary c s <;> simp [e,state]
    split <;> rfl

def hitCode (d : Nat) (c x k z r : E) :=
  let go := chooseZero r (receive d c x k z) (send d c x k z)
  chooseZero c go (chooseZero z block go)

theorem hitExact (d : Nat) (c : E) {x k r : E} {s v ks b}
    (hx : unary x s = box v) (hk : unary k s = stack ks) (hr : unary r s = bit b) (z : E) :
    unary (hitCode d c x k z r) s =
      state (hit d (unary z s) b (unary c s) v ks) + 1 := by
  simp only [hitCode,zeroEq,hr,receiveEq d _ hx hk,sendEq d _ hx hk]
  cases hc : unary c s <;> cases b <;> cases hz : unary z s <;> try rfl
  all_goals
    unfold hit receiveAt
    cases atom (wrap d v) with
    | none => rfl
    | some p => obtain ⟨_,_,_⟩ := p; rfl

#print axioms hitExact

def wireCode (g d : Nat) (x k w z r a : E) :=
  let u := one pred w
  let data := pair z (pair r x)
  let sendHit (j : E) := hitCode d (two remainder j (constant (g+1))) x k z r
  chooseZero a (ret (makeGuard (constant d) (gapCode z) (neg r) x) k)
    (chooseZero w (sendHit (one pred a))
      (eqIf a (constant 1) (ret (protect d (make 5 (pair u (pair u data)))) k)
        (eqIf a (constant 2) (ret (protect d (make 6 (pair u data))) k)
          (sendHit (sub a (constant 3))))))

theorem wireExact (g d : Nat) {x k w z r : E} {s v ks h i b}
    (hx : unary x s = box v) (hk : unary k s = stack ks)
    (hw : unary w s = h) (hz : unary z s = i) (hr : unary r s = bit b) (a : E) :
    unary (wireCode g d x k w z r a) s =
      state (step (clock g d) v ks (unary a s) (.wire h i b)) + 1 := by
  have rev : unary (neg r) s = bit (!b) := by rw [negEq,hr,negBit]
  have blank := guardExact (gapExact z s) rev hx (constant d)
  simp only [wireCode,clock_code,blank,hitExact d _ hx hk hr,hx,hk,hw,hz,hr,runRem]
  rw [step]
  simp only [clock]
  generalize unary a s = j
  cases h <;> match j with
    | 0 | 1 | 2 | _+3 =>
      simp (config := { decide := true }) only [ite_true,ite_false,Nat.succ_ne_zero,state,wrap,box]
        <;> try rfl

#print axioms wireExact
end Aperture.Graded.Code
