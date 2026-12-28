import GradedClocks.Internal.ApertureGradedBoxCode

namespace Aperture.Graded.Code
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code hiding base flags link liftCode liftExact gapCode gapExact testFlag lookup
  liftedLookup lookupExact getCode getExact Transition legalLoop legalCode legalCodeExact

abbrev Instr := Op Nat Nat

def instr : Instr → Nat
  | .launch => encode 0 0
  | .build p l => encode 1 (encode p (pool l))
  | .second p l => encode 2 (encode p (pool l))
  | .call f => encode 3 (box f)
  | .opening => encode 4 0
  | .unseal => encode 5 0
  | .transport h m r => encode 6 (encode h (encode (link m) (bit r)))
  | .wire w z r => encode 7 (encode w (encode z (bit r)))
  | .loop n g => encode 8 (encode n (box g))
  | .observe => encode 9 0
  | .ask f => encode 10 (box f)

def stack (k : List Instr) := pack (k.map instr)
def state : State Nat Nat → Nat
  | .blocked => 0
  | .run x k => encode (box x) (stack k)

def ret (x k : E) := inc (pair x k)
def block : E := constant 1
def push (tag : Nat) (data k : E) := consCode (pair (constant tag) data) k

def tag (v : E) := left (left v)
def args (v : E) := right (left v)

@[clock_code] theorem stackCons (o k) : stack (o::k) = encode (instr o) (stack k)+1 := rfl
@[clock_code] theorem retEq (x k : E) (s) :
    unary (ret x k) s = encode (unary x s) (unary k s)+1 := by
  rw [ret,incEq,pairEq]
@[clock_code] theorem pushEq (t : Nat) (x k : E) (s) :
    unary (push t x k) s = encode (encode t (unary x s)) (unary k s)+1 := by
  rw [push,consEq,pairEq,constEq]
@[clock_code] theorem makeEq (t : Nat) (x v : E) (s) :
    unary (make t x v) s = frame t (unary x s) (unary v s) := by
  rw [make,pairEq,pairEq,constEq,frame]
@[clock_code] theorem fields (t x v : Nat) :
    (decode (frame t x v)).1 = encode t x := by rw [frame,decoded]
@[clock_code] theorem negBit (b : Bool) : (if bit b = 0 then 1 else 0) = bit (!b) := by
  cases b <;> rfl
@[clock_code] theorem applyTwo (g : PR 2) (x y : E) (s) :
    unary (two g x y) s = test g (unary x s) (unary y s) := runTwo _ _ _ _
@[clock_code] theorem protectEq (d : Nat) (x : E) (s) :
    unary (protect d x) s = frame 9
      (encode d (encode (link (.shift 0)) (encode 0 (unary x s))))
      (shifted (.shift 0) false (decode (unary x s)).2) := by
  rw [protect,makeGuard,makeEq,shiftExact (constEq (link (.shift 0)) s)
    (b := false) (constEq 0 s)]
  simp only [clock_code]

attribute [clock_code] block instr ite_true ite_false Nat.succ_ne_zero

def readPool (l i k : E) :=
  ltIf i (left l) (ret (entry (right l) i) k) block

theorem readExact {l k : E} {s vs ks} (hl : unary l s = pool vs) (hk : unary k s = stack ks)
    (i : E) : unary (readPool l i k) s = state (pick vs (unary i s) ks) + 1 := by
  simp only [readPool,clock_code,hl,hk,pool]
  rw [pick]
  split
  · rename_i h
    rw [List.drop_eq_getElem_cons (show unary i s < (vs.map box).length by simpa using h),List.getElem_map,pack,Nat.add_sub_cancel,decoded]
    simp [h,state]
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt (by assumption)),state]

def buildCode (d : Nat) (x k a p l : E) :=
  let q := one pred p
  let t := two remainder a (constant 5)
  chooseZero p (readPool l (two remainder a (left l)) k)
    (chooseZero t (readPool l (two remainder (one fifth a) (left l)) k)
      (eqIf t (constant 1) (ret (protect d (make 4 (pair q l))) k)
       (eqIf t (constant 2) (ret x (push 1 (pair q l) (push 2 (pair q l) k)))
        (eqIf t (constant 3)
          (ret x (push 1 (pair q l) (push 5 (constant 0)
            (push 7 (pair (constant d) (pair (constant 0) (constant 0))) k))))
          (ret x (push 1 (pair q l) (push 5 (constant 0)
            (push 6 (pair (constant d) (pair (constant (link (gap 1))) (constant 1))) k))))))))

theorem fifthEq (a : E) (s) : unary (one fifth a) s = unary a s / 5 :=
  (runOne _ _ _).trans (runFifth _)

theorem buildExact (g d : Nat) {x k p l : E} {s v ks n vs} (hx : unary x s = box v)
    (hk : unary k s = stack ks) (hp : unary p s = n) (hl : unary l s = pool vs) (a : E) :
    unary (buildCode d x k a p l) s =
      state (step (clock g d) v ks (unary a s) (.build n vs)) + 1 := by
  unfold buildCode
  simp only [zeroEq,readExact hl hk,ifEq,applyTwo,runRem,fifthEq,leftEq,hp,hl,constEq]
  cases n with
  | zero => simp only [pool,decoded,ite_true]; rfl
  | succ n =>
    have lim := Nat.mod_lt (unary a s) (show 0 < 5 by decide)
    have lens : (decode (pool vs)).1 = vs.length := by rw [pool,decoded]
    rw [step]
    simp only [clock]
    generalize unary a s % 5 = j at *
    match j with
    | 0 | 1 | 2 | 3 | 4 =>
      simp (config := { decide := true }) only [clock_code,hx,hk,hp,hl,lens] <;> try rfl
      all_goals rw [state,wrap,box,box]; rfl
    | _ + 5 => omega

def guarded (h : Nat) (m : Link) (r : Bool) (v : Nat) :=
  frame 9 (encode h (encode (link m) (encode (bit r) v)))
    (shifted m r (decode v).2)

theorem guardRun {m r : E} {s l b} (hm : unary m s = link l)
    (hr : unary r s = bit b) (h f : E) :
    unary (makeGuard h m r f) s = guarded (unary h s) l b (unary f s) := by
  rw [makeGuard,makeEq,shiftExact hm hr]
  simp only [clock_code,hm,hr,guarded]

theorem frameGuard (h m r v) : box (.guard h m r v) = guarded h m r (box v) := by
  rw [box,guarded]

#print axioms buildExact
end Aperture.Graded.Code
