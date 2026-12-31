import PALogic.ProofCertificate
import PALogic.NumericSyntax
import ArithmeticCoding.Word

/-! Canonical numerical codes of the actual PA proof certificates.
Fuel bounds recursive decoding. Numeric syntax wrappers are shared;
this is an executable exact codec, not yet a PR realization theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate
open NumericSyntax Aperture.KB

def code : Certificate → Nat
  | .mp p q major minor => pair 0 (pack [encodeFormula p, encodeFormula q, code major, code minor])
  | .gen x p child => pair 1 (pack [x, encodeFormula p, code child])
  | .k1 p q => pair 2 (pack [encodeFormula p, encodeFormula q])
  | .k2 p q r => pair 3 (pack [encodeFormula p, encodeFormula q, encodeFormula r])
  | .k3 p q => pair 4 (pack [encodeFormula p, encodeFormula q])
  | .allDist x p q => pair 5 (pack [x, encodeFormula p, encodeFormula q])
  | .allVacuous x p => pair 6 (pack [x, encodeFormula p])
  | .allElim x t p => pair 7 (pack [x, encodeTerm t, encodeFormula p])
  | .eqRefl t => pair 8 (pack [encodeTerm t])
  | .eqSubst x t u p => pair 9 (pack [x, encodeTerm t, encodeTerm u, encodeFormula p])
  | .pa1 t => pair 10 (pack [encodeTerm t])
  | .pa2 t u => pair 11 (pack [encodeTerm t, encodeTerm u])
  | .pa3 t => pair 12 (pack [encodeTerm t])
  | .pa4 t u => pair 13 (pack [encodeTerm t, encodeTerm u])
  | .pa5 t => pair 14 (pack [encodeTerm t])
  | .pa6 t u => pair 15 (pack [encodeTerm t, encodeTerm u])
  | .ltZero t => pair 16 (pack [encodeTerm t])
  | .ltSucc t u => pair 17 (pack [encodeTerm t, encodeTerm u])
  | .ind x p => pair 18 (pack [x, encodeFormula p])

def height : Certificate → Nat
  | .mp _ _ major minor => max (height major) (height minor)+1
  | .gen _ _ child => height child+1
  | .k1 _ _ => 1
  | .k2 _ _ _ => 1
  | .k3 _ _ => 1
  | .allDist _ _ _ => 1
  | .allVacuous _ _ => 1
  | .allElim _ _ _ => 1
  | .eqRefl _ => 1
  | .eqSubst _ _ _ _ => 1
  | .pa1 _ => 1
  | .pa2 _ _ => 1
  | .pa3 _ => 1
  | .pa4 _ _ => 1
  | .pa5 _ => 1
  | .pa6 _ _ => 1
  | .ltZero _ => 1
  | .ltSucc _ _ => 1
  | .ind _ _ => 1

def read : Nat → Nat → Option Certificate
  | 0,_ => none
  | k+1,n =>
    match unpair n with
    | (0,xs) => match unpack xs with
      | [p, q, major, minor] => do
        let p' ← decodeFormula p
        let q' ← decodeFormula q
        let major' ← read k major
        let minor' ← read k minor
        pure (.mp p' q' major' minor')
      | _ => none
    | (1,xs) => match unpack xs with
      | [x, p, child] => do
        let p' ← decodeFormula p
        let child' ← read k child
        pure (.gen x p' child')
      | _ => none
    | (2,xs) => match unpack xs with
      | [p, q] => do
        let p' ← decodeFormula p
        let q' ← decodeFormula q
        pure (.k1 p' q')
      | _ => none
    | (3,xs) => match unpack xs with
      | [p, q, r] => do
        let p' ← decodeFormula p
        let q' ← decodeFormula q
        let r' ← decodeFormula r
        pure (.k2 p' q' r')
      | _ => none
    | (4,xs) => match unpack xs with
      | [p, q] => do
        let p' ← decodeFormula p
        let q' ← decodeFormula q
        pure (.k3 p' q')
      | _ => none
    | (5,xs) => match unpack xs with
      | [x, p, q] => do
        let p' ← decodeFormula p
        let q' ← decodeFormula q
        pure (.allDist x p' q')
      | _ => none
    | (6,xs) => match unpack xs with
      | [x, p] => do
        let p' ← decodeFormula p
        pure (.allVacuous x p')
      | _ => none
    | (7,xs) => match unpack xs with
      | [x, t, p] => do
        let t' ← decodeTerm t
        let p' ← decodeFormula p
        pure (.allElim x t' p')
      | _ => none
    | (8,xs) => match unpack xs with
      | [t] => do
        let t' ← decodeTerm t
        pure (.eqRefl t')
      | _ => none
    | (9,xs) => match unpack xs with
      | [x, t, u, p] => do
        let t' ← decodeTerm t
        let u' ← decodeTerm u
        let p' ← decodeFormula p
        pure (.eqSubst x t' u' p')
      | _ => none
    | (10,xs) => match unpack xs with
      | [t] => do
        let t' ← decodeTerm t
        pure (.pa1 t')
      | _ => none
    | (11,xs) => match unpack xs with
      | [t, u] => do
        let t' ← decodeTerm t
        let u' ← decodeTerm u
        pure (.pa2 t' u')
      | _ => none
    | (12,xs) => match unpack xs with
      | [t] => do
        let t' ← decodeTerm t
        pure (.pa3 t')
      | _ => none
    | (13,xs) => match unpack xs with
      | [t, u] => do
        let t' ← decodeTerm t
        let u' ← decodeTerm u
        pure (.pa4 t' u')
      | _ => none
    | (14,xs) => match unpack xs with
      | [t] => do
        let t' ← decodeTerm t
        pure (.pa5 t')
      | _ => none
    | (15,xs) => match unpack xs with
      | [t, u] => do
        let t' ← decodeTerm t
        let u' ← decodeTerm u
        pure (.pa6 t' u')
      | _ => none
    | (16,xs) => match unpack xs with
      | [t] => do
        let t' ← decodeTerm t
        pure (.ltZero t')
      | _ => none
    | (17,xs) => match unpack xs with
      | [t, u] => do
        let t' ← decodeTerm t
        let u' ← decodeTerm u
        pure (.ltSucc t' u')
      | _ => none
    | (18,xs) => match unpack xs with
      | [x, p] => do
        let p' ← decodeFormula p
        pure (.ind x p')
      | _ => none
    | _ => none

theorem read_code (c : Certificate) (k : Nat) (h : height c ≤ k) :
    read k (code c) = some c := by
  induction c generalizing k with
  | mp p q major minor ih₁ ih₂ =>
    cases k with
    | zero => simp [height] at h
    | succ k =>
      have h₁ : height major ≤ k := by simp [height] at h; omega
      have h₂ : height minor ≤ k := by simp [height] at h; omega
      simp [read,code,unpack_pack,ih₁ k h₁,ih₂ k h₂]
  | gen x p child ih =>
    cases k with
    | zero => simp [height] at h
    | succ k =>
      have h' : height child ≤ k := by simpa [height] using h
      simp [read,code,unpack_pack,ih k h']
  | _ => cases k <;> simp_all [height,read,code,unpack_pack]

def encode (c : Certificate) : Nat := pair (height c) (code c)

def decode (n : Nat) : Option Certificate :=
  match read (unpair n).1 (unpair n).2 with
  | none => none
  | some c => if encode c=n then some c else none

@[simp] theorem decode_encode (c : Certificate) : decode (encode c)=some c := by
  change (match read (unpair (pair (height c) (code c))).1 (unpair (pair (height c) (code c))).2 with
    | none=>none | some q=>if encode q=encode c then some q else none)=some c
  simp [read_code c (height c) (Nat.le_refl _)]

theorem encode_of_decode {n : Nat} {c : Certificate} (h : decode n=some c) : encode c=n := by
  unfold decode at h
  split at h
  next => contradiction
  next c' e =>
    split at h
    next he => cases h; exact he
    next => contradiction

#print axioms read_code
#print axioms decode_encode
#print axioms encode_of_decode
end PALogic.Spec.PA.Certificate
