import L2Logic.ACA0CertificateCode
import L2Logic.RCA0Certificate
import ArithmeticCoding.IndexedCourse
import ArithmeticCoding.PairingOrder
import ArithmeticCoding.Numeric

/-!
# Numerical production of two-sorted Hilbert proofs

Search terms · proof encoder | course-of-values recursion | numerical
reification | universal arithmetic identities | RCA WKL ACA ATR Pi11

The five checkers use the same certificate datatype. The tree transport
below preserves even ill-formed inferences. It computes the canonical
height and body together, with the actual serialized PR interpreter.
-/
set_option autoImplicit false

namespace L2Logic.NumericProofs
open L2Logic L2Logic.ACA0 L2Logic.L2
open PALogic.Spec.PA (Term)
open L2Logic.CodedOmega (termHeight termCode formHeight formCode)
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

namespace Tree

/-- Direct recursive pairing with the subproofs first. A node carries
only the heights of its local axiom or formula data. There is no global
fuel field and no embedded serialized list of proof bodies. -/
def write : Certificate → Nat
  | .ax a => encode 0 (encode a.code a.height) + 1
  | .extra p => encode 1 (encode (formCode p) (formHeight p)) + 1
  | .mp p q a b => encode 2 (encode (encode (write a) (write b))
      (encode (formCode p) (encode (formCode q) (max (formHeight p) (formHeight q))))) + 1
  | .gen0 i p a => encode 3 (encode (write a) (encode i (encode (formCode p) (formHeight p)))) + 1
  | .gen1 i p a => encode 4 (encode (write a) (encode i (encode (formCode p) (formHeight p)))) + 1

private def largest {n} (x y : PR n) := ltIf x y y x
private theorem runLargest {n} (x y : PR n) (v) :
    (largest x y).eval v = max (x.eval v) (y.eval v) := by
  rw [largest, runLt]
  split <;> omega

private def consPR {n} (x xs : PR n) := inc (pair x xs)
private theorem runCons {n} (x xs : PR n) (v) :
    (consPR x xs).eval v = encode (x.eval v) (xs.eval v) + 1 := by
  rw [consPR, runInc, runPair]

private def readChild (key : PR 2) : PR 2 := lookupPrev (.proj 1) (.proj 0) key

private def leaf (tag data : PR 2) : PR 2 :=
  pair (inc (one second data)) (pair tag (one first data))

private def binary (a b u v h : PR 2) : PR 2 :=
  pair (inc (largest h (largest (one first a) (one first b))))
    (pair (constant 2) (consPR u (consPR v (consPR (one second a)
      (consPR (one second b) .zero)))))

private def generalize (tag a u v h : PR 2) : PR 2 :=
  pair (inc (largest h (one first a)))
    (pair tag (consPR u (consPR v (consPR (one second a) .zero))))

private def step : PR 2 :=
  let node := one pred (.proj 0 : PR 2)
  let t := one first node
  let data := one second node
  let kids := one first data
  let info := one second data
  let u := one first info
  let v := one first (one second info)
  let h := one second (one second info)
  ltIf t (constant 2) (leaf t data)
    (eqIf t (constant 2) (binary (readChild (one first kids)) (readChild (one second kids)) u v h)
      (generalize t (readChild kids) u v h))

def recode := coursePR step

private def state (n : Nat) := cons n (cons (pack (valueTable step n)) Fin.elim0)

private theorem get (k : PR 2) (n : Nat) (h : k.eval (state n) < n) :
    (readChild k).eval (state n) = unary recode (k.eval (state n)) := by
  rw [recode, coursePRExact]
  exact lookupPrevValue _ _ _ _ _ rfl h

private theorem mpLT (i j t : Nat) :
    i < encode 2 (encode (encode i j) t) + 1 ∧ j < encode 2 (encode (encode i j) t) + 1 := by
  have := encode_leRight 2 (encode (encode i j) t)
  have := encode_leLeft (encode i j) t
  have := encode_leRight i j
  have := encode_leLeft i j
  omega

private theorem genLT (i j t : Nat) : i < encode t (encode i j) + 1 := by
  have := encode_leRight t (encode i j)
  have := encode_leLeft i j
  omega

private theorem cur (n) : (PR.proj (0 : Fin 2)).eval (state n) = n := rfl

theorem recode_exact (c : Certificate) : unary recode (write c) = Certificate.encode c := by
  induction c with
  | ax a =>
    rw [recode, coursePRExact]
    change step.eval (state _) = _
    simp only [step, runLt, runOne, runPred, runFirst, runSecond, runConstant, cur, write,
      Nat.add_sub_cancel, decoded, show 0 < 2 by decide, ite_true, leaf, runPair, runInc,
      Certificate.encode, Certificate.height, Certificate.bodyCode]
  | extra p =>
    rw [recode, coursePRExact]
    change step.eval (state _) = _
    simp only [step, runLt, runOne, runPred, runFirst, runSecond, runConstant, cur, write,
      Nat.add_sub_cancel, decoded, show 1 < 2 by decide, ite_true, leaf, runPair, runInc,
      Certificate.encode, Certificate.height, Certificate.bodyCode]
  | mp p q a b ha hb =>
    rw [recode, coursePRExact]
    change step.eval (state _) = _
    simp only [step, runLt, runEq, runOne, runPred, runFirst, runConstant, cur, write,
      Nat.add_sub_cancel, decoded, Nat.lt_irrefl, ite_false, ite_true]
    simp only [binary, runPair, runLargest, runInc, runOne, runFirst, runSecond, runPred, cur,
      Nat.add_sub_cancel, decoded, runConstant, runCons]
    rw [get, get]
    · simp only [runOne, runFirst, runSecond, runPred, cur, Nat.add_sub_cancel, decoded,
        ha, hb, Certificate.encode, Certificate.height, Certificate.bodyCode, pack]
      rfl
    · simp only [runOne,runFirst,runSecond,cur,runPred,Nat.add_sub_cancel,decoded]
      exact (mpLT _ _ _).2
    · simp only [runOne,runFirst,runSecond,cur,runPred,Nat.add_sub_cancel,decoded]
      exact (mpLT _ _ _).1
  | gen0 i p a ha | gen1 i p a ha =>
    rw [recode, coursePRExact]
    change step.eval (state _) = _
    simp only [step, runLt, runEq, runOne, runPred, runFirst, runConstant, cur, write,
      Nat.add_sub_cancel, decoded, show ¬3 < 2 by decide, show ¬4 < 2 by decide,
      show ¬3 = 2 by decide, show ¬4 = 2 by decide, ite_false]
    simp only [generalize, runPair, runLargest, runInc, runOne, runFirst, runSecond, runPred,
      cur, Nat.add_sub_cancel, decoded, runCons]
    rw [get]
    · simp only [runOne, runFirst, runSecond, runPred, cur, Nat.add_sub_cancel, decoded,
        ha, Certificate.encode, Certificate.height, Certificate.bodyCode, pack]
      rfl
    · simp only [runOne,runFirst,runSecond,cur,runPred,Nat.add_sub_cancel,decoded]
      exact genLT _ _ _

/-- Input parsing is independent of the target decoder. Local height
bounds suffice for the shared axiom and formula alphabets. -/
def parse : Nat → Nat → Option Certificate
  | 0, _ => none
  | _+1, 0 => none
  | k+1, n+1 =>
    let (tag, data) := decode n
    let (xs, info) := decode data
    let (u, vh) := decode info
    let (v, h) := decode vh
    match tag with
    | 0 => (AxCertificate.read info xs).map .ax
    | 1 => (CodedOmega.readForm info xs).map .extra
    | 2 => do
      let p ← CodedOmega.readForm h u
      let q ← CodedOmega.readForm h v
      let a ← parse k (decode xs).1
      let b ← parse k (decode xs).2
      pure (.mp p q a b)
    | 3 => do
      let p ← CodedOmega.readForm h v
      let a ← parse k xs
      pure (.gen0 u p a)
    | 4 => do
      let p ← CodedOmega.readForm h v
      let a ← parse k xs
      pure (.gen1 u p a)
    | _ => none

theorem parse_write (c : Certificate) (k : Nat) (bound : write c ≤ k) :
    parse k (write c) = some c := by
  induction c generalizing k with
  | ax a | extra a =>
    cases k with
    | zero => simp [write] at bound
    | succ k =>
      simp [write, parse, AxCertificate.read_code, CodedOmega.readForm_code]
  | mp p q a b ha hb =>
    cases k with
    | zero => simp [write] at bound
    | succ k =>
      rw [write] at bound
      have h := mpLT (write a) (write b)
        (encode (formCode p) (encode (formCode q) (max (formHeight p) (formHeight q))))
      simp [write, parse, CodedOmega.readForm_code p _ (Nat.le_max_left _ (formHeight q)),
        CodedOmega.readForm_code q _ (Nat.le_max_right (formHeight p) _), ha k (by omega), hb k (by omega)]
  | gen0 i p a ha | gen1 i p a ha =>
    cases k with
    | zero => simp [write] at bound
    | succ k =>
      rw [write] at bound
      have lt : write a ≤ k := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (genLT _ _ _) bound)
      simp [write, parse, CodedOmega.readForm_code, ha k lt]

/-- Rechecking the local annotations and tag form rules out noncanonical
codes, including redundant heights. -/
def read (n : Nat) : Option Certificate := do
  let c ← parse n n
  if write c = n then some c else none

theorem read_write (c : Certificate) : read (write c) = some c := by
  simp [read,parse_write]

theorem canonical (n : Nat) (c : Certificate) (h : read n = some c) : write c = n := by
  obtain ⟨d,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; assumption
  · contradiction

theorem distinct :
    ∃ c : Certificate, (∀ w, RCA0.Accepts w c c.conclusion) ∧ write c ≠ c.encode := by
  let p := L2.Form.eq (.var 0) (.var 0)
  refine ⟨.ax (.k1 p p), fun _ => ⟨trivial,trivial,rfl⟩, ?_⟩
  apply Nat.ne_of_gt
  change encode 3 (encode 0 9) < encode 0 (encode 9 2) + 1
  exact Nat.lt_succ_of_lt (encode_lt_of_sum_lt (by decide))

end Tree

/-- Two host rules for the universal closures of adding zero and
multiplying by zero. The request names a variable and a number of
successors. The numerical input contains neither a target formula nor
a certificate. -/
inductive Request where
  | addZero (x n : Nat)
  | mulZero (x n : Nat)

namespace Request

def term (x : Nat) : Nat → Term
  | 0 => .var x
  | n+1 => .succ (term x n)

def goal : Request → L2.Form
  | .addZero x n => .all0 x (.eq (.add (term x n) .zero) (term x n))
  | .mulZero x n => .all0 x (.eq (.mul (term x n) .zero) .zero)

def expand : Request → Certificate
  | .addZero x n => .gen0 x (.eq (.add (term x n) .zero) (term x n)) (.ax (.pa3 (term x n)))
  | .mulZero x n => .gen0 x (.eq (.mul (term x n) .zero) .zero) (.ax (.pa5 (term x n)))

theorem accepted (T : L2.Form → Prop) (r : Request) :
    Certificate.Accepts T r.expand r.goal := by
  cases r <;> exact ⟨⟨trivial,rfl⟩,rfl⟩

theorem restricted (w : Bool) (r : Request) : RCA0.Accepts w r.expand r.goal := by
  refine ⟨?_, accepted _ r⟩
  cases r <;> exact trivial

def write : Request → Nat
  | .addZero x n => encode 0 (encode x n)
  | .mulZero x n => encode 1 (encode x n)

def read (m : Nat) : Option Request :=
  let (op, data) := decode m
  let (x, n) := decode data
  if op = 0 then some (.addZero x n)
  else if op = 1 then some (.mulZero x n)
  else none

theorem read_write (r : Request) : read (write r) = some r := by
  cases r <;> simp [write, read]

theorem canonical (m : Nat) (r : Request) (h : read m = some r) : write r = m := by
  have em := encoded m
  cases e : decode m with
  | mk op u =>
    have eu := encoded u
    cases f : decode u with
    | mk x n =>
      simp only [e] at em
      simp only [f] at eu
      simp only [read, e, f] at h
      split at h
      · subst op; cases h; rw [write,eu,em]
      · split at h
        · subst op; cases h; rw [write,eu,em]
        · contradiction

private def succPR : PR 1 := pair (constant 2) (.proj 0)

private theorem successor (x n : Nat) :
    test (iterate succPR) n (encode 0 x) = termCode (term x n) := by
  rw [runIterate]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop, ih, term, termCode]
    unfold unary succPR
    rw [runPair, runConstant]
    rfl

private theorem height (x n : Nat) : termHeight (term x n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [term,termHeight,ih]

/-- Construct the proof directly in the public numerical syntax.
The first argument chooses the arithmetic constructor, the second
chooses its axiom certificate. -/
private def emit (op ax : Nat) (x n t rhs : PR 1) : PR 1 :=
  let lhs := pair (constant op) (pair t (pair (constant 1) .zero))
  let p := pair .zero (pair lhs rhs)
  let a := pair (constant ax) (inc (pair t .zero))
  let b := pair .zero a
  let body := pair (constant 3) (inc (pair x (inc (pair p (inc (pair b .zero))))))
  pair (inc (inc (inc (inc n)))) body

/-- Zero is the failure code. Successful outputs are one plus
Certificate.encode of the original Hilbert proof. -/
def program : PR 1 :=
  let op := one first (.proj 0 : PR 1)
  let data := one second (.proj 0 : PR 1)
  let x := one first data
  let n := one second data
  let t := two (iterate succPR) n (pair .zero x)
  eqIf op .zero (inc (emit 3 13 x n t t))
    (eqIf op (constant 1) (inc (emit 4 15 x n t (pair (constant 1) .zero))) .zero)

private theorem outHeight (r : Request) :
    r.expand.height = match r with | .addZero _ n | .mulZero _ n => n + 4 := by
  cases r <;>
    simp only [expand,Certificate.height,AxCertificate.height,formHeight,termHeight,height] <;>
    omega

private theorem runZero {n} (v : Fin n → Nat) : (PR.zero : PR n).eval v = 0 := rfl
private theorem runArg (m : Nat) : (PR.proj (0 : Fin 1)).eval (cons m Fin.elim0) = m := rfl

theorem onRequest (r : Request) :
    unary program r.write = r.expand.encode + 1 := by
  rw [Certificate.encode, outHeight]
  unfold unary
  cases r <;>
    simp only [program, emit, runEq, runPair, runFirst, runSecond, runConstant, runZero,
      runArg, runInc, runOne, runTwo, write, decoded, ite_true, show ¬1 = 0 by decide,
      ite_false, successor, expand, Certificate.bodyCode, AxCertificate.code, formCode,
      termCode, CodedOmega.pair, pack]

theorem malformed (m : Nat) (h : read m = none) : unary program m = 0 := by
  have h0 : (decode m).1 ≠ 0 := by
    intro e
    simp [read,e] at h
  have h1 : (decode m).1 ≠ 1 := by
    intro e
    simp [read,e] at h
  unfold unary
  simp only [program,runEq,runOne,runFirst,runArg,runZero,runConstant,h0,h1,ite_false]

theorem rejected_iff (m : Nat) : unary program m = 0 ↔ 2 ≤ (decode m).1 := by
  have bad : read m = none ↔ 2 ≤ (decode m).1 := by
    simp only [read]
    split
    · simp; omega
    · split <;> simp <;> omega
  rw [← bad]
  cases h : read m with
  | none => exact iff_of_true (malformed m h) rfl
  | some r =>
    rw [← canonical m r h, onRequest]
    simp

end Request
end L2Logic.NumericProofs
