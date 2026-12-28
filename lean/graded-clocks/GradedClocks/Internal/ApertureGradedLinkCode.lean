import GradedClocks.Internal.ApertureLinkCode
import GradedClocks.Internal.ApertureGradedRank

namespace Aperture.Graded.Code
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code hiding base flags link liftCode liftExact gapCode gapExact testFlag lookup
  liftedLookup lookupExact getCode getExact Transition legalLoop legalCode legalCodeExact

/-! A pin is encoded by opt: 0 for no pin, c+1 for a pin on colour c.
The length of the pin prefix is explicit; the shift beyond it is separate. -/

def base : Link → Nat
  | .shift n => n
  | .lift _ l => base l

def flags : Link → Word
  | .shift _ => []
  | .lift p l => opt p :: flags l

def link (l : Link) := encode (flags l).length (encode (base l) (pack (flags l)))

def liftCode (p m : E) :=
  pair (inc (left m)) (pair (left (right m)) (consCode p (right (right m))))

theorem liftExact {p m : E} {s l b} (hp : unary p s = opt b) (e : unary m s = link l) :
    unary (liftCode p m) s = link (.lift b l) := by
  simp only [liftCode,clock_code,e,hp,link,flags,base,List.length_cons,pack]

theorem freeLift {m : E} {s l} (e : unary m s = link l) :
    unary (liftCode (constant 0) m) s = link (.lift none l) :=
  liftExact (b := none) (constEq 0 s) e

-- Gap z has z unpinned levels followed by shift one.
def gapCode (z : E) :=
  two (iterate (liftCode (constant 0) (.proj 0))) z (constant (link (.shift 1)))

theorem gapExact (z : E) (s) : unary (gapCode z) s = link (gap (unary z s)) := by
  unfold gapCode
  have h (i) : loop (unary (liftCode (constant 0) (.proj 0))) i (link (.shift 1)) =
      link (gap i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [loop,ih,gap]
      exact freeLift (varEq _)
  exact (runTwo _ _ _ _).trans ((runIterate _ _ _).trans (by rw [runConstant]; exact h _))

def testFlag (c f : Nat) : Bool := f == 0 || f == c+1

def lookup (r : Bool) (c : Nat) (m : Link) (i : Nat) : Option Nat :=
  if i < (flags m).length then
    if testFlag c (decode (pack ((flags m).drop i) - 1)).1 then some i else none
  else if r then
    if i < (flags m).length + base m then none else some (i-base m)
  else some (i+base m)

theorem liftedLookup (r : Bool) (c : Nat) (m m' : Link) (a i : Nat)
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

theorem lookupExact (r : Bool) (c : Nat) (m : Link) (i : Nat) : lookup r c m i = m.get r c i := by
  induction m generalizing i with
  | shift n => simp [lookup,flags,base,Link.get]
  | lift p m ih =>
    cases i with
    | zero =>
      cases p with
      | none => simp [lookup,flags,opt,pack,decoded,testFlag,Link.get]
      | some j =>
        by_cases e : j = c <;> simp [lookup,flags,opt,pack,decoded,testFlag,Link.get,e]
    | succ i => rw [liftedLookup r c m (.lift p m) (opt p) i rfl rfl,ih,Link.get]

def getCode (r c m i : E) :=
  let depth := left m
  let n := left (right m)
  let f := entry (right (right m)) i
  let yes := inc i
  let no := constant 0
  let flagged := chooseZero f yes (eqIf f (inc c) yes no)
  ltIf i depth flagged
    (chooseZero r (inc (add i n)) (ltIf i (add depth n) no (inc (sub i n))))

theorem getExact {r c m i : E} {s b p l j} (hr : unary r s = bit b)
    (hc : unary c s = p) (hm : unary m s = link l) (hi : unary i s = j) :
    unary (getCode r c m i) s = opt (l.get b p j) := by
  rw [← lookupExact]
  simp only [getCode,clock_code,hr,hc,hm,hi,link,lookup]
  split
  · simp only [testFlag,Bool.or_eq_true,beq_iff_eq]
    split <;> split <;> simp_all [opt]
  · cases b <;> simp [bit,opt]
    split <;> rfl

#print axioms getExact
end Aperture.Graded.Code
