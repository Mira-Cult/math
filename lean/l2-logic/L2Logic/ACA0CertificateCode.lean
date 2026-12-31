import L2Logic.ACA0Certificate
import L2Logic.CodedSyntaxDecode
import ArithmeticCoding.Word

/-! Literal natural-number codes of the existing ACA0 proof
certificates. Bounded decoding rejects malformed inputs and the
canonical decoder accepts exactly the original encoding. The
checker remains executable; a primitive-recursive realization of
its numerical implementation is a separate theorem. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0
open L2Logic.CodedOmega L2Logic.L2 PALogic.Spec.PA Aperture.KB

namespace AxCertificate
def code : AxCertificate→Nat
  | .k1 p q => pair 0 (pack [formCode p, formCode q])
  | .k2 p q r => pair 1 (pack [formCode p, formCode q, formCode r])
  | .k3 p q => pair 2 (pack [formCode p, formCode q])
  | .all0Dist x p q => pair 3 (pack [x, formCode p, formCode q])
  | .all0Vacuous x p => pair 4 (pack [x, formCode p])
  | .all0Elim x t p => pair 5 (pack [x, termCode t, formCode p])
  | .all1Dist X p q => pair 6 (pack [X, formCode p, formCode q])
  | .all1Vacuous X p => pair 7 (pack [X, formCode p])
  | .all1Elim X Y p => pair 8 (pack [X, Y, formCode p])
  | .eqRefl t => pair 9 (pack [termCode t])
  | .eqSubst x t u p => pair 10 (pack [x, termCode t, termCode u, formCode p])
  | .pa1 t => pair 11 (pack [termCode t])
  | .pa2 t u => pair 12 (pack [termCode t, termCode u])
  | .pa3 t => pair 13 (pack [termCode t])
  | .pa4 t u => pair 14 (pack [termCode t, termCode u])
  | .pa5 t => pair 15 (pack [termCode t])
  | .pa6 t u => pair 16 (pack [termCode t, termCode u])
  | .ltZero t => pair 17 (pack [termCode t])
  | .ltSucc t u => pair 18 (pack [termCode t, termCode u])
  | .ind x p => pair 19 (pack [x, formCode p])
  | .arithComp x X p => pair 20 (pack [x, X, formCode p])

def height : AxCertificate→Nat
  | .k1 p q => max (1) (max (formHeight p) (formHeight q))
  | .k2 p q r => max (1) (max (formHeight p) (max (formHeight q) (formHeight r)))
  | .k3 p q => max (1) (max (formHeight p) (formHeight q))
  | .all0Dist _ p q => max (1) (max (formHeight p) (formHeight q))
  | .all0Vacuous _ p => max (1) (formHeight p)
  | .all0Elim _ t p => max (1) (max (termHeight t) (formHeight p))
  | .all1Dist _ p q => max (1) (max (formHeight p) (formHeight q))
  | .all1Vacuous _ p => max (1) (formHeight p)
  | .all1Elim _ _ p => max (1) (formHeight p)
  | .eqRefl t => max (1) (termHeight t)
  | .eqSubst _ t u p => max (1) (max (termHeight t) (max (termHeight u) (formHeight p)))
  | .pa1 t => max (1) (termHeight t)
  | .pa2 t u => max (1) (max (termHeight t) (termHeight u))
  | .pa3 t => max (1) (termHeight t)
  | .pa4 t u => max (1) (max (termHeight t) (termHeight u))
  | .pa5 t => max (1) (termHeight t)
  | .pa6 t u => max (1) (max (termHeight t) (termHeight u))
  | .ltZero t => max (1) (termHeight t)
  | .ltSucc t u => max (1) (max (termHeight t) (termHeight u))
  | .ind _ p => max (1) (formHeight p)
  | .arithComp _ _ p => max (1) (formHeight p)

def read (k : Nat) (n : Nat) : Option AxCertificate :=
  match unpair n with
  | (0,ls) => match unpack ls with
    | [p, q] => do let p' ← readForm k p; let q' ← readForm k q; pure (.k1 p' q')
    | _ => none
  | (1,ls) => match unpack ls with
    | [p, q, r] => do let p' ← readForm k p; let q' ← readForm k q; let r' ← readForm k r; pure (.k2 p' q' r')
    | _ => none
  | (2,ls) => match unpack ls with
    | [p, q] => do let p' ← readForm k p; let q' ← readForm k q; pure (.k3 p' q')
    | _ => none
  | (3,ls) => match unpack ls with
    | [x, p, q] => do let p' ← readForm k p; let q' ← readForm k q; pure (.all0Dist x p' q')
    | _ => none
  | (4,ls) => match unpack ls with
    | [x, p] => do let p' ← readForm k p; pure (.all0Vacuous x p')
    | _ => none
  | (5,ls) => match unpack ls with
    | [x, t, p] => do let t' ← readTerm k t; let p' ← readForm k p; pure (.all0Elim x t' p')
    | _ => none
  | (6,ls) => match unpack ls with
    | [X, p, q] => do let p' ← readForm k p; let q' ← readForm k q; pure (.all1Dist X p' q')
    | _ => none
  | (7,ls) => match unpack ls with
    | [X, p] => do let p' ← readForm k p; pure (.all1Vacuous X p')
    | _ => none
  | (8,ls) => match unpack ls with
    | [X, Y, p] => do let p' ← readForm k p; pure (.all1Elim X Y p')
    | _ => none
  | (9,ls) => match unpack ls with
    | [t] => do let t' ← readTerm k t; pure (.eqRefl t')
    | _ => none
  | (10,ls) => match unpack ls with
    | [x, t, u, p] => do let t' ← readTerm k t; let u' ← readTerm k u; let p' ← readForm k p; pure (.eqSubst x t' u' p')
    | _ => none
  | (11,ls) => match unpack ls with
    | [t] => do let t' ← readTerm k t; pure (.pa1 t')
    | _ => none
  | (12,ls) => match unpack ls with
    | [t, u] => do let t' ← readTerm k t; let u' ← readTerm k u; pure (.pa2 t' u')
    | _ => none
  | (13,ls) => match unpack ls with
    | [t] => do let t' ← readTerm k t; pure (.pa3 t')
    | _ => none
  | (14,ls) => match unpack ls with
    | [t, u] => do let t' ← readTerm k t; let u' ← readTerm k u; pure (.pa4 t' u')
    | _ => none
  | (15,ls) => match unpack ls with
    | [t] => do let t' ← readTerm k t; pure (.pa5 t')
    | _ => none
  | (16,ls) => match unpack ls with
    | [t, u] => do let t' ← readTerm k t; let u' ← readTerm k u; pure (.pa6 t' u')
    | _ => none
  | (17,ls) => match unpack ls with
    | [t] => do let t' ← readTerm k t; pure (.ltZero t')
    | _ => none
  | (18,ls) => match unpack ls with
    | [t, u] => do let t' ← readTerm k t; let u' ← readTerm k u; pure (.ltSucc t' u')
    | _ => none
  | (19,ls) => match unpack ls with
    | [x, p] => do let p' ← readForm k p; pure (.ind x p')
    | _ => none
  | (20,ls) => match unpack ls with
    | [x, X, p] => do let p' ← readForm k p; pure (.arithComp x X p')
    | _ => none
  | _ => none

theorem read_code (a : AxCertificate) (k : Nat) (h : height a≤k) :
    read k (code a)=some a := by
  cases a <;> simp only [height,Nat.max_le] at h
  all_goals simp_all [read,code,unpair_pair,unpack_pack,readTerm_code,readForm_code]

end AxCertificate

namespace Certificate
def bodyCode : Certificate→Nat
  | .ax a => pair 0 a.code
  | .extra p => pair 1 (formCode p)
  | .mp p q a b => pair 2 (pack [formCode p,formCode q,bodyCode a,bodyCode b])
  | .gen0 x p a => pair 3 (pack [x,formCode p,bodyCode a])
  | .gen1 X p a => pair 4 (pack [X,formCode p,bodyCode a])

def height : Certificate→Nat
  | .ax a => a.height+1
  | .extra p => formHeight p+1
  | .mp p q a b => max (max (formHeight p) (formHeight q)) (max (height a) (height b))+1
  | .gen0 _ p a | .gen1 _ p a => max (formHeight p) (height a)+1

def readBody : Nat→Nat→Option Certificate
  | 0,_ => none
  | k+1,n => match unpair n with
    | (0,a) => (AxCertificate.read k a).map .ax
    | (1,p) => (readForm k p).map .extra
    | (2,ls) => match unpack ls with
      | [p,q,a,b] => do let p' ← readForm k p; let q' ← readForm k q; let a' ← readBody k a; let b' ← readBody k b; pure (.mp p' q' a' b')
      | _ => none
    | (3,ls) => match unpack ls with
      | [x,p,a] => do let p' ← readForm k p; let a' ← readBody k a; pure (.gen0 x p' a')
      | _ => none
    | (4,ls) => match unpack ls with
      | [X,p,a] => do let p' ← readForm k p; let a' ← readBody k a; pure (.gen1 X p' a')
      | _ => none
    | _ => none

theorem readBody_code (c : Certificate) (k : Nat) (h : height c≤k) :
    readBody k (bodyCode c)=some c := by
  induction c generalizing k with
  | ax a =>
    cases k with
    | zero => simp [height] at h
    | succ k =>
      have ha : a.height≤k := by simpa [height] using h
      simp [readBody,bodyCode,AxCertificate.read_code a k ha]
  | extra p =>
    cases k with
    | zero => simp [height] at h
    | succ k =>
      have hp : formHeight p≤k := by simpa [height] using h
      simp [readBody,bodyCode,readForm_code p k hp]
  | mp p q a b ih jh =>
    cases k with
    | zero => simp [height] at h
    | succ k =>
      have hm : formHeight p≤k ∧ formHeight q≤k ∧ height a≤k ∧ height b≤k := by simpa [height,Nat.max_le] using h
      simp [readBody,bodyCode,unpack_pack,readForm_code p k hm.1,readForm_code q k hm.2.1,ih k hm.2.2.1,jh k hm.2.2.2]
  | gen0 x p a ih =>
    cases k with
    | zero => simp [height] at h
    | succ k =>
      have hm : formHeight p≤k ∧ height a≤k := by simpa [height,Nat.max_le] using h
      simp [readBody,bodyCode,unpack_pack,readForm_code p k hm.1,ih k hm.2]
  | gen1 X p a ih =>
    cases k with
    | zero => simp [height] at h
    | succ k =>
      have hm : formHeight p≤k ∧ height a≤k := by simpa [height,Nat.max_le] using h
      simp [readBody,bodyCode,unpack_pack,readForm_code p k hm.1,ih k hm.2]

def encode (c : Certificate) : Nat := pair (height c) (bodyCode c)

def decode (n : Nat) : Option Certificate :=
  match readBody (unpair n).1 (unpair n).2 with
  | none => none
  | some c => if encode c=n then some c else none

@[simp] theorem decode_encode (c : Certificate) : decode (encode c)=some c := by
  change (match readBody (unpair (pair (height c) (bodyCode c))).1 (unpair (pair (height c) (bodyCode c))).2 with
    | none=>none | some a=> if encode a=encode c then some a else none)=some c
  simp [readBody_code c (height c) (Nat.le_refl _)]

theorem encode_of_decode {n : Nat} {c : Certificate} (h : decode n=some c) : encode c=n := by
  unfold decode at h
  split at h
  next => contradiction
  next c' e =>
    split at h
    next he => cases h; exact he
    next => contradiction

def checkNat (extra : L2.Form→Bool) (n : Nat) (p : L2.Form) : Bool :=
  match decode n with
  | none => false
  | some c => check extra c p

theorem checkNatExact {extra : L2.Form→Bool} {T : L2.Form→Prop} (h : ∀ p, extra p=true ↔ T p)
    (n : Nat) (p : L2.Form) : checkNat extra n p=true ↔ ∃ c, encode c=n ∧ Accepts T c p := by
  unfold checkNat
  cases e : decode n with
  | none =>
    constructor
    · simp
    · rintro ⟨c,eq,_⟩
      rw [←eq,decode_encode] at e
      contradiction
  | some c =>
    rw [checkExact h]
    constructor
    · intro hc; exact ⟨c,encode_of_decode e,hc⟩
    · rintro ⟨d,eq,hd⟩
      have ed : decode n=some d := eq ▸ decode_encode d
      rw [e] at ed; cases ed
      exact hd

#print axioms decode_encode
#print axioms encode_of_decode
#print axioms checkNatExact
end Certificate
end L2Logic.ACA0
