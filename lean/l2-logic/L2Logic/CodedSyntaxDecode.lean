import L2Logic.CodedOmega

/-! Executable decoding of the actual existing Cantor-coded PA terms
and L2 formulas. A finite fuel bounds malformed inputs. The round-trip
theorems quantify over all sufficiently large fuels. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega
open PALogic.Spec.PA

def termHeight : Term→Nat
  | .var _ | .zero => 1
  | .succ t => termHeight t+1
  | .add t u | .mul t u => max (termHeight t) (termHeight u)+1

def readTerm : Nat→Nat→Option Term
  | 0,_ => none
  | k+1,n =>
    match unpair n with
    | (0,x) => some (.var x)
    | (1,0) => some .zero
    | (2,x) => (readTerm k x).map .succ
    | (3,x) => do let t ← readTerm k (unpair x).1; let u ← readTerm k (unpair x).2; pure (.add t u)
    | (4,x) => do let t ← readTerm k (unpair x).1; let u ← readTerm k (unpair x).2; pure (.mul t u)
    | _ => none

@[simp] theorem unpair_pair (a b : Nat) : unpair (pair a b)=(a,b) :=
  Aperture.Batch.decoded a b

theorem readTerm_code (t : Term) (k : Nat) (h : termHeight t≤k) :
    readTerm k (termCode t)=some t := by
  induction t generalizing k with
  | var x => cases k <;> simp_all [termHeight,readTerm,termCode]
  | zero => cases k <;> simp_all [termHeight,readTerm,termCode]
  | succ t ih =>
    cases k with
    | zero => simp [termHeight] at h
    | succ k =>
      have ht : termHeight t≤k := by simpa [termHeight] using h
      simp [readTerm,termCode,ih k ht]
  | add t u ih jh =>
    cases k with
    | zero => simp [termHeight] at h
    | succ k =>
      have ht : termHeight t≤k := by have := Nat.le_max_left (termHeight t) (termHeight u); simp [termHeight] at h; omega
      have hu : termHeight u≤k := by have := Nat.le_max_right (termHeight t) (termHeight u); simp [termHeight] at h; omega
      simp [readTerm,termCode,ih k ht,jh k hu]
  | mul t u ih jh =>
    cases k with
    | zero => simp [termHeight] at h
    | succ k =>
      have ht : termHeight t≤k := by have := Nat.le_max_left (termHeight t) (termHeight u); simp [termHeight] at h; omega
      have hu : termHeight u≤k := by have := Nat.le_max_right (termHeight t) (termHeight u); simp [termHeight] at h; omega
      simp [readTerm,termCode,ih k ht,jh k hu]

def formHeight : L2.Form→Nat
  | .eq t u | .lt t u => max (termHeight t) (termHeight u)+1
  | .mem t _ => termHeight t+1
  | .imp p q => max (formHeight p) (formHeight q)+1
  | .neg p | .all0 _ p | .all1 _ p => formHeight p+1

def readForm : Nat→Nat→Option L2.Form
  | 0,_ => none
  | k+1,n =>
    match unpair n with
    | (0,x) => do let t ← readTerm k (unpair x).1; let u ← readTerm k (unpair x).2; pure (.eq t u)
    | (1,x) => do let t ← readTerm k (unpair x).1; let u ← readTerm k (unpair x).2; pure (.lt t u)
    | (2,x) => do let t ← readTerm k (unpair x).1; pure (.mem t (unpair x).2)
    | (3,x) => do let p ← readForm k (unpair x).1; let q ← readForm k (unpair x).2; pure (.imp p q)
    | (4,x) => (readForm k x).map .neg
    | (5,x) => (readForm k (unpair x).2).map (.all0 (unpair x).1)
    | (6,x) => (readForm k (unpair x).2).map (.all1 (unpair x).1)
    | _ => none

theorem readForm_code (p : L2.Form) (k : Nat) (h : formHeight p≤k) :
    readForm k (formCode p)=some p := by
  induction p generalizing k with
  | eq t u =>
    cases k with
    | zero => simp [formHeight] at h
    | succ k =>
      have ht : termHeight t≤k := by have := Nat.le_max_left (termHeight t) (termHeight u); simp [formHeight] at h; omega
      have hu : termHeight u≤k := by have := Nat.le_max_right (termHeight t) (termHeight u); simp [formHeight] at h; omega
      simp [readForm,formCode,readTerm_code t k ht,readTerm_code u k hu]
  | lt t u =>
    cases k with
    | zero => simp [formHeight] at h
    | succ k =>
      have ht : termHeight t≤k := by have := Nat.le_max_left (termHeight t) (termHeight u); simp [formHeight] at h; omega
      have hu : termHeight u≤k := by have := Nat.le_max_right (termHeight t) (termHeight u); simp [formHeight] at h; omega
      simp [readForm,formCode,readTerm_code t k ht,readTerm_code u k hu]
  | mem t X =>
    cases k with
    | zero => simp [formHeight] at h
    | succ k =>
      have ht : termHeight t≤k := by simpa [formHeight] using h
      simp [readForm,formCode,readTerm_code t k ht]
  | imp p q ih jh =>
    cases k with
    | zero => simp [formHeight] at h
    | succ k =>
      have hp : formHeight p≤k := by have := Nat.le_max_left (formHeight p) (formHeight q); simp [formHeight] at h; omega
      have hq : formHeight q≤k := by have := Nat.le_max_right (formHeight p) (formHeight q); simp [formHeight] at h; omega
      simp [readForm,formCode,ih k hp,jh k hq]
  | neg p ih =>
    cases k with
    | zero => simp [formHeight] at h
    | succ k =>
      have hp : formHeight p≤k := by simpa [formHeight] using h
      simp [readForm,formCode,ih k hp]
  | all0 X p ih =>
    cases k with
    | zero => simp [formHeight] at h
    | succ k =>
      have hp : formHeight p≤k := by simpa [formHeight] using h
      simp [readForm,formCode,ih k hp]
  | all1 X p ih =>
    cases k with
    | zero => simp [formHeight] at h
    | succ k =>
      have hp : formHeight p≤k := by simpa [formHeight] using h
      simp [readForm,formCode,ih k hp]

#print axioms readTerm_code
#print axioms readForm_code
end L2Logic.CodedOmega

namespace L2Logic.CodedOmega
/-- Canonical self-delimiting formula code, using the exact height as
bounded parser fuel. Noncanonical padding is rejected. -/
def encodeFormula (p : L2.Form) : Nat := pair (formHeight p) (formCode p)

def decodeFormula (n : Nat) : Option L2.Form :=
  match readForm (unpair n).1 (unpair n).2 with
  | none => none
  | some p => if encodeFormula p=n then some p else none

@[simp] theorem decodeFormula_encode (p : L2.Form) :
    decodeFormula (encodeFormula p)=some p := by
  change (match readForm (unpair (pair (formHeight p) (formCode p))).1 (unpair (pair (formHeight p) (formCode p))).2 with
    | none=>none | some q=>if encodeFormula q=encodeFormula p then some q else none)=some p
  simp [readForm_code p (formHeight p) (Nat.le_refl _)]

theorem encodeFormula_of_decode {n : Nat} {p : L2.Form} (h : decodeFormula n=some p) :
    encodeFormula p=n := by
  unfold decodeFormula at h
  split at h
  next => contradiction
  next q e =>
    split at h
    next he => cases h; exact he
    next => contradiction

#print axioms decodeFormula_encode
#print axioms encodeFormula_of_decode
end L2Logic.CodedOmega
