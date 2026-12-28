import GradedClocks.Internal.ApertureNumeric

namespace Aperture.Code
open Bridge Batch KB

abbrev E := PR 1
def left (x : E) := one first x
def right (x : E) := one second x
def neg (x : E) := chooseZero x (constant 1) (constant 0)
def entry (w i : E) := hd (nth i w)
def consCode (u v : E) := inc (pair u v)
def bit (b : Bool) := if b then 1 else 0
def opt : Option Nat → Nat
  | none => 0
  | some n => n+1

@[clock_code] theorem varEq (s) : unary (.proj 0) s = s := rfl
@[clock_code] theorem constEq (n s) : unary (constant n) s = n := runConstant _ _
@[clock_code] theorem incEq (x : E) (s) : unary (inc x) s = unary x s + 1 := rfl
@[clock_code] theorem pairEq (x y : E) (s) :
    unary (pair x y) s = encode (unary x s) (unary y s) := runPair _ _ _
@[clock_code] theorem leftEq (x : E) (s) :
    unary (left x) s = (decode (unary x s)).1 := (runOne _ _ _).trans (runFirst _)
@[clock_code] theorem rightEq (x : E) (s) :
    unary (right x) s = (decode (unary x s)).2 := (runOne _ _ _).trans (runSecond _)
@[clock_code] theorem zeroEq (x y z : E) (s) : unary (chooseZero x y z) s =
    if unary x s = 0 then unary y s else unary z s := runChoose _ _ _ _
@[clock_code] theorem ifEq (x y z w : E) (s) : unary (eqIf x y z w) s =
    if unary x s = unary y s then unary z s else unary w s := runEq _ _ _ _ _
@[clock_code] theorem ltEq (x y z w : E) (s) : unary (ltIf x y z w) s =
    if unary x s < unary y s then unary z s else unary w s := runLt _ _ _ _ _
@[clock_code] theorem addEq (x y : E) (s) :
    unary (add x y) s = unary x s + unary y s := runAdd _ _ _
@[clock_code] theorem subEq (x y : E) (s) :
    unary (sub x y) s = unary x s - unary y s := runSub _ _ _
@[clock_code] theorem predEq (x : E) (s) :
    unary (one pred x) s = unary x s - 1 := (runOne _ _ _).trans (runPred _)
@[clock_code] theorem consEq (x y : E) (s) :
    unary (consCode x y) s = encode (unary x s) (unary y s)+1 := by
  rw [consCode,incEq,pairEq]
@[clock_code] theorem hdEq (x : E) (s) :
    unary (hd x) s = (decode (unary x s - 1)).1 := runHd _ _
@[clock_code] theorem tlEq (x : E) (s) :
    unary (tl x) s = (decode (unary x s - 1)).2 := runTl _ _
@[clock_code] theorem negEq (x : E) (s) :
    unary (neg x) s = if unary x s = 0 then 1 else 0 := by
  simp only [neg,clock_code]
@[clock_code] theorem entryEq (x i : E) (s) : unary (entry x i) s =
    (decode (test (iterate tails) (unary i s) (unary x s) - 1)).1 := by
  rw [entry,hdEq,nth]
  exact congrArg (fun y => (decode (y-1)).1) (runTwo _ _ _ _)

attribute [clock_code] decoded Nat.add_sub_cancel dropCode

def base : Link → Nat
  | .shift n => n
  | .lift _ l | .wrongPin l => base l

def flags : Link → Word
  | .shift _ => []
  | .lift b l => bit b :: flags l
  | .wrongPin l => 2 :: flags l

def link (l : Link) := encode (flags l).length (encode (base l) (pack (flags l)))

def liftCode (b : Bool) (m : E) :=
  pair (inc (left m)) (pair (left (right m)) (consCode (constant (bit b)) (right (right m))))

theorem liftExact (b : Bool) {m : E} {s l} (e : unary m s = link l) :
    unary (liftCode b m) s = link (.lift b l) := by
  simp only [liftCode,clock_code,e,link,flags,base,List.length_cons,pack]

-- Gap z has z unpinned levels followed by shift one.
def gapCode (z : E) :=
  two (iterate (liftCode false (.proj 0))) z (constant (link (.shift 1)))

theorem gapExact (z : E) (s) : unary (gapCode z) s = link (gap (unary z s)) := by
  unfold gapCode
  have h (i) : loop (unary (liftCode false (.proj 0))) i (link (.shift 1)) =
      link (gap i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [loop,ih,gap]
      exact liftExact false (varEq _)
  exact (runTwo _ _ _ _).trans ((runIterate _ _ _).trans (by rw [runConstant]; exact h _))


def testFlag (c : Bool) (f : Nat) : Bool :=
  if f = 0 then true else if f = 1 then !c else c

def lookup (r c : Bool) (m : Link) (i : Nat) : Option Nat :=
  if i < (flags m).length then
    if testFlag c (decode (pack ((flags m).drop i) - 1)).1 then some i else none
  else if r then
    if i < (flags m).length + base m then none else some (i-base m)
  else some (i+base m)

theorem liftedLookup (r c : Bool) (m m' : Link) (a i : Nat)
    (f : flags m' = a :: flags m) (e : base m' = base m) :
    lookup r c m' (i+1) = (lookup r c m i).map Nat.succ := by
  simp only [lookup,f,e,List.length_cons,List.drop_succ_cons,Nat.succ_lt_succ_iff,
    Nat.succ_add]
  split
  · split <;> rfl
  · split
    · split
      · rfl
      · simp only [Option.map_some]
        congr 1
        omega
    · rfl

theorem lookupExact (r c : Bool) (m : Link) (i : Nat) : lookup r c m i = m.get r c i := by
  induction m generalizing i with
  | shift n => simp [lookup,flags,base,Link.get]
  | lift p m ih =>
    cases i with
    | zero =>
      cases p <;> cases c <;>
        simp [lookup,flags,bit,pack,decoded,testFlag,Link.get]
    | succ i => rw [liftedLookup r c m (.lift p m) (bit p) i rfl rfl,ih,Link.get]
  | wrongPin m ih =>
    cases i with
    | zero => cases c <;> simp [lookup,flags,pack,decoded,testFlag,Link.get]
    | succ i => rw [liftedLookup r c m (.wrongPin m) 2 i rfl rfl,ih,Link.get]

def getCode (r c m i : E) :=
  let depth := left m
  let n := left (right m)
  let f := entry (right (right m)) i
  let yes := inc i
  let no := constant 0
  let flagged := chooseZero f yes
    (eqIf f (constant 1) (chooseZero c yes no) (chooseZero c no yes))
  ltIf i depth flagged
    (chooseZero r (inc (add i n)) (ltIf i (add depth n) no (inc (sub i n))))

theorem getExact {r c m i : E} {s b p l j} (hr : unary r s = bit b)
    (hc : unary c s = bit p) (hm : unary m s = link l) (hi : unary i s = j) :
    unary (getCode r c m i) s = opt (l.get b p j) := by
  rw [← lookupExact]
  simp only [getCode,clock_code,hr,hc,hm,hi,link,lookup]
  split
  · unfold testFlag
    cases p <;> simp [bit] <;> grind [opt]
  · cases b <;> simp [bit,opt]
    split <;> rfl

#print axioms getExact
end Aperture.Code
