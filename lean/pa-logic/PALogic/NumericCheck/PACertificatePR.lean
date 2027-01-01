import PALogic.CertificateCode
import PALogic.NumericCheck.PASyntaxPR
import PALogic.NumericCheck.PAVarsPR
import PALogic.NumericCheck.PASubstPR
import ArithmeticCoding.WordIndex

/-! Literal PR checker for the canonical 19-rule PA certificate code.
A nonzero table row carries the exact certificate height and raw
conclusion. Formula/term fields use the existing canonical wrappers. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate
open NumericSyntax Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

namespace NumericalCheck
variable {k : Nat}
def tagged (tag : Nat) (a : PR k) := Aperture.Code.pair (constant tag) a
def bin (tag : Nat) (a b : PR k) := tagged tag (Aperture.Code.pair a b)
def raw (a : PR k) := one second a
def ht (a : PR k) := one first a
def eqBit (a b : PR k) := eqIf a b (constant 1) .zero
def negBit (a : PR k) := chooseZero a (constant 1) .zero
def allBits : List (PR k) → PR k
  | [] => constant 1
  | a::l => chooseZero a .zero (allBits l)
def maxPR (a b : PR k) := ltIf a b b a
def termOK (a : PR k) := one termValidPR a
def formOK (a : PR k) := one formValidPR a
def subst (p x t : PR k) := two formSubPR p (Aperture.Code.pair x t)
def safe (p x t : PR k) := two safePR p (Aperture.Code.pair x t)
def fresh (p x : PR k) := negBit (two freePR p x)
def imp (a b : PR k) := bin 3 a b
def neg (a : PR k) := tagged 4 a
def all (x a : PR k) := bin 5 x a
def disj (a b : PR k) := imp (neg a) b
def conj (a b : PR k) := neg (imp a (neg b))
def iff (a b : PR k) := conj (imp a b) (imp b a)
def var (x : PR k) := tagged 0 x
def zero : PR k := tagged 1 .zero
def succ (t : PR k) := tagged 2 t
def eq (t u : PR k) := bin 0 t u
def lt (t u : PR k) := bin 1 t u

def field (i : Nat) : PR 2 := two wordGetDPR (constant i) (.proj 0)
def payload : PR 2 := one second (.proj 0)
def fld (i : Nat) : PR 2 := two wordGetDPR (constant i) payload

def checked (n : Nat) (g : List (PR 2)) (h p : PR 2) : PR 2 :=
  chooseZero (allBits (eqBit (one wordLengthPR payload) (constant n)::g)) .zero
    (Aperture.Code.pair h p)

def leaf (n : Nat) (g : List (PR 2)) (p : PR 2) := checked n g (constant 1) p

def rule (tag : Nat) : PR 2 :=
  let a := fld 0
  let b := fld 1
  let c := fld 2
  let d := fld 3
  let p := raw a
  let q := raw b
  let r := raw c
  let z := raw d
  let i := PR.proj (0:Fin 2)
  let v := PR.proj (1:Fin 2)
  let C := lookupPrev v i c
  let D := lookupPrev v i d
  match tag with
  | 0 => checked 4 [formOK a,formOK b,ht C,ht D,eqBit (raw C) (imp p q),eqBit (raw D) p] (inc (maxPR (ht C) (ht D))) q
  | 1 => checked 3 [formOK b,ht C,eqBit (raw C) q] (inc (ht C)) (all a q)
  | 2 => leaf 2 [formOK a,formOK b] (imp p (imp q p))
  | 3 => leaf 3 [formOK a,formOK b,formOK c] (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  | 4 => leaf 2 [formOK a,formOK b] (imp (imp (neg q) (neg p)) (imp p q))
  | 5 => leaf 3 [formOK b,formOK c] (imp (all a (imp q r)) (imp (all a q) (all a r)))
  | 6 => leaf 2 [formOK b,fresh q a] (imp q (all a q))
  | 7 => leaf 3 [termOK b,formOK c,safe r a q] (imp (all a r) (subst r a q))
  | 8 => leaf 1 [termOK a] (eq p p)
  | 9 => leaf 4 [termOK b,termOK c,formOK d,safe z a q,safe z a r] (imp (eq q r) (imp (subst z a q) (subst z a r)))
  | 10 => leaf 1 [termOK a] (neg (eq (succ p) zero))
  | 11 => leaf 2 [termOK a,termOK b] (imp (eq (succ p) (succ q)) (eq p q))
  | 12 => leaf 1 [termOK a] (eq (bin 3 p zero) p)
  | 13 => leaf 2 [termOK a,termOK b] (eq (bin 3 p (succ q)) (succ (bin 3 p q)))
  | 14 => leaf 1 [termOK a] (eq (bin 4 p zero) zero)
  | 15 => leaf 2 [termOK a,termOK b] (eq (bin 4 p (succ q)) (bin 3 (bin 4 p q) p))
  | 16 => leaf 1 [termOK a] (neg (lt p zero))
  | 17 => leaf 2 [termOK a,termOK b] (iff (lt p (succ q)) (disj (lt p q) (eq p q)))
  | 18 => leaf 2 [formOK b,safe q a zero,safe q a (succ (var a))]
    (imp (subst q a zero) (imp (all a (imp q (subst q a (succ (var a))))) (all a q)))
  | _ => .zero

def select : List Nat → PR 2
  | [] => .zero
  | t::ts => eqIf (one first (.proj 0)) (constant t) (rule t) (select ts)

def step : PR 2 := select (List.range 19)
def rows : PR 1 := coursePR step

def checkedPR : PR 2 :=
  let p := PR.proj (0:Fin 2)
  let f := PR.proj (1:Fin 2)
  let r := one rows (raw p)
  allBits [ht r,eqBit (ht r) (ht p),formOK f,eqBit (raw r) (raw f)]

private theorem selectExact (ts : List Nat) (tag w s : Nat) :
    test (select ts) (Aperture.Batch.encode tag w) s = if tag∈ts then test (rule tag) (Aperture.Batch.encode tag w) s else 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold select test
    rw [runEq,runOne,runFirst,runConstant]
    change (if (Aperture.Batch.decode (Aperture.Batch.encode tag w)).1=t then test (rule t) (Aperture.Batch.encode tag w) s else test (select ts) (Aperture.Batch.encode tag w) s) = _
    rw [decoded,ih]
    by_cases h : tag=t
    · subst tag;simp; rfl
    · simp [h]; rfl

theorem stepExact (tag w s : Nat) : test step (Aperture.Batch.encode tag w) s = test (rule tag) (Aperture.Batch.encode tag w) s := by
  rw [step,selectExact]
  simp only [List.mem_range]
  split
  · rfl
  · rename_i h
    have e : rule tag = .zero := by
      match tag with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => omega
      | n+19 => rfl
    rw [e];rfl

theorem rowRule (tag w : Nat) : unary rows (Aperture.Batch.encode tag w) = test (rule tag) (Aperture.Batch.encode tag w) (pack (valueTable step (Aperture.Batch.encode tag w))) := by
  rw [rows,coursePRExact,stepExact]

#print axioms rowRule
end NumericalCheck
end PALogic.Spec.PA.Certificate
