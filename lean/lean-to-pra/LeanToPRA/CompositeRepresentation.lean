import LeanToPRA.Representation
import ArithmeticCoding.WordIndex

/-! Compositional, canonical PRA encodings of products, optional values
and finite lists. Every nested representation carries its original
numerical guard; the composed guards are literal primitive-recursive
programs, correct also on malformed codes. -/
set_option autoImplicit false
set_option warningAsError true
namespace LeanToPRA
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

inductive ProductKey (K L : Type)
inductive OptionKey (K : Type)
inductive ListKey (K : Type)

def andGuard {n : Nat} (p q : PR n) : PR n :=
  eqIf p (constant 1) (eqIf q (constant 1) (constant 1) .zero) .zero

theorem andGuardExact {n : Nat} (p q : PR n) (v : Fin n → Nat) :
    (andGuard p q).eval v = 1 ↔ p.eval v = 1 ∧ q.eval v = 1 := by
  unfold andGuard
  simp only [runEq,runConstant]
  by_cases h : p.eval v = 1 <;> by_cases k : q.eval v = 1 <;> simp [h,k,PR.eval]

inductive BooleanKey

def boolCode : Bool → Nat
  | false => 0
  | true => 1

def boolDecode : Nat → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

instance booleanRepresentation : PRARepresentation BooleanKey Bool where
  encode := boolCode
  decode := boolDecode
  valid := fun c=>c=0 ∨ c=1
  encodeValid := by intro b; cases b <;> simp [boolCode]
  roundtrip := by intro b; cases b <;> rfl
  decodeSound := by
    intro c b h
    cases c with
    | zero => simp [boolDecode] at h; subst b; exact ⟨.inl rfl,rfl⟩
    | succ c =>
      cases c with
      | zero => simp [boolDecode] at h; subst b; exact ⟨.inr rfl,rfl⟩
      | succ c => simp [boolDecode] at h
  decodeComplete := by intro c h; rcases h with rfl|rfl; exact ⟨false,rfl⟩; exact ⟨true,rfl⟩
  guardPR := eqIf (.proj 0) .zero (constant 1)
    (eqIf (.proj 0) (constant 1) (constant 1) .zero)
  guardExact := by
    intro c; unfold unary
    simp only [runEq,runConstant,PR.eval]
    change (if c=0 then 1 else if c=1 then 1 else 0)=1 ↔ c=0 ∨ c=1
    by_cases h : c=0 <;> by_cases k : c=1 <;> simp [h,k]

namespace Composite

variable {K L A B : Type}
variable (ra : PRARepresentation K A) (rb : PRARepresentation L B)

def productEncode (ab : A × B) : Nat := encode (ra.encode ab.1) (rb.encode ab.2)
def productValid (c : Nat) : Prop := ra.valid (decode c).1 ∧ rb.valid (decode c).2
def productDecode (c : Nat) : Option (A × B) := do
  let a ← ra.decode (decode c).1
  let b ← rb.decode (decode c).2
  pure (a,b)

theorem productDecodeSound (c : Nat) (ab : A × B)
    (h : productDecode ra rb c = some ab) :
    productValid ra rb c ∧ productEncode ra rb ab = c := by
  unfold productDecode at h
  cases ha : ra.decode (decode c).1 with
  | none => simp [ha] at h
  | some a =>
    cases hb : rb.decode (decode c).2 with
    | none => simp [ha,hb] at h
    | some b =>
      simp [ha,hb] at h
      subst ab
      obtain ⟨va,ea⟩ := ra.decodeSound _ _ ha
      obtain ⟨vb,eb⟩ := rb.decodeSound _ _ hb
      exact ⟨⟨va,vb⟩,by rw [productEncode,ea,eb,encoded]⟩

instance productRepresentation [a : PRARepresentation K A] [b : PRARepresentation L B] :
    PRARepresentation (ProductKey K L) (A × B) where
  encode := productEncode a b
  decode := productDecode a b
  valid := productValid a b
  encodeValid := by intro x; unfold productEncode productValid; rw [decoded]; exact ⟨a.encodeValid _,b.encodeValid _⟩
  roundtrip := by intro x; cases x; simp [productEncode,productDecode,decoded,a.roundtrip,b.roundtrip]
  decodeSound := productDecodeSound a b
  decodeComplete := by
    intro c h
    obtain ⟨x,hx⟩ := a.decodeComplete _ h.1
    obtain ⟨y,hy⟩ := b.decodeComplete _ h.2
    exact ⟨(x,y),by simp [productDecode,hx,hy]⟩
  guardPR := andGuard (one a.guardPR (one first (.proj 0)))
    (one b.guardPR (one second (.proj 0)))
  guardExact := by
    intro c
    unfold unary
    rw [andGuardExact,runOne,runOne,runFirst,runOne,runOne,runSecond]
    exact and_congr (a.guardExact _) (b.guardExact _)

def optionEncode : Option A → Nat
  | none => 0
  | some x => ra.encode x + 1

def optionDecode : Nat → Option (Option A)
  | 0 => some none
  | n+1 => (ra.decode n).map some

def optionValid : Nat → Prop
  | 0 => True
  | n+1 => ra.valid n

instance optionRepresentation [a : PRARepresentation K A] : PRARepresentation (OptionKey K) (Option A) where
  encode := optionEncode a
  decode := optionDecode a
  valid := optionValid a
  encodeValid := by intro x; cases x <;> simp [optionEncode,optionValid,a.encodeValid]
  roundtrip := by intro x; cases x <;> simp [optionEncode,optionDecode,a.roundtrip]
  decodeSound := by
    intro c x h
    cases c with
    | zero => simp [optionDecode] at h; subst x; exact ⟨trivial,rfl⟩
    | succ c =>
      cases hd : a.decode c with
      | none => simp [optionDecode,hd] at h
      | some y =>
        simp [optionDecode,hd] at h
        subst x
        obtain ⟨v,e⟩ := a.decodeSound _ _ hd
        exact ⟨v,congrArg Nat.succ e⟩
  decodeComplete := by
    intro c h
    cases c with
    | zero => exact ⟨none,rfl⟩
    | succ c =>
      obtain ⟨x,hx⟩ := a.decodeComplete c h
      exact ⟨some x,by simp [optionDecode,hx]⟩
  guardPR := chooseZero (.proj 0) (constant 1) (one a.guardPR (one pred (.proj 0)))
  guardExact := by
    intro c
    unfold unary
    rw [runChoose,runConstant,runOne,runOne,runPred]
    cases c with
    | zero => change (if 0=0 then 1 else unary a.guardPR 0)=1 ↔ True; simp

    | succ c =>
      change (if c+1=0 then 1 else unary a.guardPR (c+1-1))=1 ↔ a.valid c
      simpa using a.guardExact c

/-- Scan exactly the first `n` entries of a packed word using the supplied
literal numerical element predicate. Unused positions are not tested. -/
def prefixGuard (guard : PR 1) : PR 2 :=
  .recN (constant 1)
    (andGuard (.proj 0) (one guard (two wordGetDPR (.proj 1) (.proj 2))))

theorem prefixGuardExact (guard : PR 1) (n : Nat) (w : List Nat) :
    test (prefixGuard guard) n (pack w) = 1 ↔
      ∀ i<n, unary guard ((w[i]?).getD 0) = 1 := by
  induction n with
  | zero => change 1=1 ↔ _; simp
  | succ n ih =>
    change (andGuard (.proj 0) (one guard (two wordGetDPR (.proj 1) (.proj 2)))).eval
      (cons (test (prefixGuard guard) n (pack w)) (cons n (cons (pack w) Fin.elim0))) = 1 ↔ _
    rw [andGuardExact,runOne,runTwo]
    change (test (prefixGuard guard) n (pack w) = 1 ∧ unary guard (test wordGetDPR n (pack w)) = 1) ↔ _
    rw [ih,wordGetDExact]
    constructor
    · intro h i hi
      by_cases e : i=n
      · subst i; exact h.2
      · exact h.1 i (by omega)
    · intro h; exact ⟨fun i hi=>h i (by omega),h n (by omega)⟩

def wordGuard (guard : PR 1) : PR 1 :=
  two (prefixGuard guard) (one wordLengthPR (.proj 0)) (.proj 0)

theorem wordGuardExact (guard : PR 1) (w : List Nat) :
    unary (wordGuard guard) (pack w) = 1 ↔ ∀ c ∈ w, unary guard c = 1 := by
  unfold unary wordGuard
  rw [runTwo,runOne]
  change test (prefixGuard guard) (unary wordLengthPR (pack w)) (pack w)=1 ↔ _
  rw [wordLengthExact,prefixGuardExact]
  constructor
  · intro h c hc
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hc
    have k := h i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some,e] at k
    exact k
  · intro h i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact h _ (List.getElem_mem hi)

def listEncode (xs : List A) : Nat := pack (xs.map ra.encode)

def listDecodeWord : List Nat → Option (List A)
  | [] => some []
  | c::cs => do
    let x ← ra.decode c
    let xs ← listDecodeWord cs
    pure (x::xs)

def listDecode (c : Nat) : Option (List A) := listDecodeWord ra (unpack c)
def listValid (c : Nat) : Prop := ∀ x ∈ unpack c, ra.valid x

theorem listDecodeWordSound (xs : List Nat) (ys : List A)
    (h : listDecodeWord ra xs = some ys) :
    (∀ c∈xs, ra.valid c) ∧ ys.map ra.encode = xs := by
  induction xs generalizing ys with
  | nil =>
    simp [listDecodeWord] at h
    subst ys
    simp
  | cons c cs ih =>
    cases hc : ra.decode c with
    | none => simp [listDecodeWord,hc] at h
    | some x =>
      cases hs : listDecodeWord ra cs with
      | none => simp [listDecodeWord,hc,hs] at h
      | some zs =>
        simp [listDecodeWord,hc,hs] at h
        subst ys
        obtain ⟨v,e⟩ := ra.decodeSound c x hc
        obtain ⟨vs,es⟩ := ih zs hs
        refine ⟨?_,by simp [e,es]⟩
        intro d hd
        rcases List.mem_cons.mp hd with rfl|hh
        · exact v
        · exact vs d hh

theorem listDecodeWordRoundtrip (xs : List A) :
    listDecodeWord ra (xs.map ra.encode) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listDecodeWord,ra.roundtrip,ih]

theorem listDecodeWordComplete (xs : List Nat) (h : ∀ x∈xs,ra.valid x) :
    ∃ ys, listDecodeWord ra xs = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons c cs ih =>
    obtain ⟨x,hx⟩ := ra.decodeComplete c (h c (by simp))
    obtain ⟨ys,hy⟩ := ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    exact ⟨x::ys,by simp [listDecodeWord,hx,hy]⟩

instance listRepresentation [a : PRARepresentation K A] : PRARepresentation (ListKey K) (List A) where
  encode := listEncode a
  decode := listDecode a
  valid := listValid a
  encodeValid := by
    intro xs c hc
    rw [listEncode,unpack_pack] at hc
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    exact a.encodeValid _
  roundtrip := by
    intro xs
    unfold listEncode listDecode
    rw [unpack_pack,listDecodeWordRoundtrip]
  decodeSound := by
    intro c xs h
    obtain ⟨v,e⟩ := listDecodeWordSound a _ _ h
    exact ⟨v,by rw [listEncode,e,pack_unpack]⟩
  decodeComplete := fun c h=>listDecodeWordComplete a (unpack c) h
  guardPR := wordGuard a.guardPR
  guardExact := by
    intro c
    rw [←show pack (unpack c)=c from pack_unpack c,wordGuardExact]
    simp only [listValid,unpack_pack,a.guardExact]

#print axioms productRepresentation
#print axioms optionRepresentation
#print axioms listRepresentation
#print axioms wordGuardExact
end Composite
end LeanToPRA
