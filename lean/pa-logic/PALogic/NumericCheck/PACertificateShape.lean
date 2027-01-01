import PALogic.NumericCheck.PACertificateLeaves

/-! The actual PA certificate wire format has a fixed field roster at
each tag. This independent typed readback is used to reject all malformed
numeric inputs, not merely invalid well-formed derivation trees. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Certificate.NumericalCheck
open NumericSyntax Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

inductive Kind where | num | term | form | proof deriving DecidableEq

def Kind.Value : Kind → Type
  | .num => Nat
  | .term => Term
  | .form => Form
  | .proof => Certificate

def Kind.code : (k : Kind) → k.Value → Nat
  | .num, x => x
  | .term, t => encodeTerm t
  | .form, p => encodeFormula p
  | .proof, c => c.code

def Values : List Kind → Type
  | [] => Unit
  | k::ks => k.Value × Values ks

def valueCodes : (ks : List Kind) → Values ks → List Nat
  | [], _ => []
  | k::ks, (a,b) => k.code a :: valueCodes ks b

def shape : Nat → List Kind
  | 0 => [.form,.form,.proof,.proof]
  | 1 => [.num,.form,.proof]
  | 2 => [.form,.form]
  | 3 => [.form,.form,.form]
  | 4 => [.form,.form]
  | 5 => [.num,.form,.form]
  | 6 => [.num,.form]
  | 7 => [.num,.term,.form]
  | 8 => [.term]
  | 9 => [.num,.term,.term,.form]
  | 10 => [.term]
  | 11 => [.term,.term]
  | 12 => [.term]
  | 13 => [.term,.term]
  | 14 => [.term]
  | 15 => [.term,.term]
  | 16 => [.term]
  | 17 => [.term,.term]
  | 18 => [.num,.form]
  | _ => []

def assemble : (tag : Nat) → Values (shape tag) → Certificate
  | 0, (p,q,a,b,_) => .mp p q a b
  | 1, (x,p,a,_) => .gen x p a
  | 2, (p,q,_) => .k1 p q
  | 3, (p,q,r,_) => .k2 p q r
  | 4, (p,q,_) => .k3 p q
  | 5, (x,p,q,_) => .allDist x p q
  | 6, (x,p,_) => .allVacuous x p
  | 7, (x,t,p,_) => .allElim x t p
  | 8, (t,_) => .eqRefl t
  | 9, (x,t,u,p,_) => .eqSubst x t u p
  | 10, (t,_) => .pa1 t
  | 11, (t,u,_) => .pa2 t u
  | 12, (t,_) => .pa3 t
  | 13, (t,u,_) => .pa4 t u
  | 14, (t,_) => .pa5 t
  | 15, (t,u,_) => .pa6 t u
  | 16, (t,_) => .ltZero t
  | 17, (t,u,_) => .ltSucc t u
  | 18, (x,p,_) => .ind x p
  | _n+19, _ => .eqRefl .zero

theorem assembleExact (tag : Nat) (h : tag<19) (v : Values (shape tag)) :
    (assemble tag v).code = Aperture.Batch.encode tag (pack (valueCodes (shape tag) v)) := by
  match tag with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
  | n+19 => omega

/-- Shape-only constraint roster for every rule. A numeral field needs
no constraint; proof fields require a positive previous row height. -/
def guardKind (k : Kind) (j : Nat) : PR 2 :=
  match k with
  | .num => constant 1
  | .term => termOK (fld j)
  | .form => formOK (fld j)
  | .proof => ht (lookupPrev (.proj 1) (.proj 0) (fld j))

private theorem checkedShape (n : Nat) (g : List (PR 2)) (h p : PR 2) (tag : Nat) (w : Word) (s : Nat)
    (hn : test (checked n g h p) (Aperture.Batch.encode tag (pack w)) s ≠ 0) :
    w.length=n ∧ ∀ f∈g, test f (Aperture.Batch.encode tag (pack w)) s≠0 := by
  rw [checkedExact] at hn
  split at hn
  · assumption
  · contradiction

/-- For each of the 19 actual local rule branches, all required syntax
fields are tested by the actual literal branch, independently of its
additional derivation-rule constraints. -/
theorem ruleShape (tag : Nat) (w : Word) (s : Nat)
    (h : test (rule tag) (Aperture.Batch.encode tag (pack w)) s≠0) :
    tag<19 ∧ w.length=(shape tag).length ∧
    ∀ j (hj : j<(shape tag).length),
      test (guardKind ((shape tag)[j]) j) (Aperture.Batch.encode tag (pack w)) s≠0 := by
  match tag with
  | 0 =>
    simp only [rule] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | 1 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    | 2 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
    | 3 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
    | j+4 => simp [shape] at hj <;> omega
  | 1 =>
    simp only [rule] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact Nat.one_ne_zero
    | 1 => exact hg _ (List.mem_cons_self)
    | 2 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    | j+3 => simp [shape] at hj <;> omega
  | 2 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | 1 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    | j+2 => simp [shape] at hj <;> omega
  | 3 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | 1 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    | 2 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
    | j+3 => simp [shape] at hj <;> omega
  | 4 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | 1 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    | j+2 => simp [shape] at hj <;> omega
  | 5 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact Nat.one_ne_zero
    | 1 => exact hg _ (List.mem_cons_self)
    | 2 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    | j+3 => simp [shape] at hj <;> omega
  | 6 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact Nat.one_ne_zero
    | 1 => exact hg _ (List.mem_cons_self)
    | j+2 => simp [shape] at hj <;> omega
  | 7 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact Nat.one_ne_zero
    | 1 => exact hg _ (List.mem_cons_self)
    | 2 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    | j+3 => simp [shape] at hj <;> omega
  | 8 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | j+1 => simp [shape] at hj <;> omega
  | 9 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact Nat.one_ne_zero
    | 1 => exact hg _ (List.mem_cons_self)
    | 2 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    | 3 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
    | j+4 => simp [shape] at hj <;> omega
  | 10 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | j+1 => simp [shape] at hj <;> omega
  | 11 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | 1 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    | j+2 => simp [shape] at hj <;> omega
  | 12 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | j+1 => simp [shape] at hj <;> omega
  | 13 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | 1 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    | j+2 => simp [shape] at hj <;> omega
  | 14 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | j+1 => simp [shape] at hj <;> omega
  | 15 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | 1 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    | j+2 => simp [shape] at hj <;> omega
  | 16 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | j+1 => simp [shape] at hj <;> omega
  | 17 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact hg _ (List.mem_cons_self)
    | 1 => exact hg _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    | j+2 => simp [shape] at hj <;> omega
  | 18 =>
    simp only [rule,leaf] at h
    obtain ⟨hl,hg⟩ := checkedShape _ _ _ _ _ _ _ h
    refine ⟨by decide,hl,?_⟩
    intro j hj
    match j with
    | 0 => exact Nat.one_ne_zero
    | 1 => exact hg _ (List.mem_cons_self)
    | j+2 => simp [shape] at hj <;> omega
  | n+19 => exact False.elim (h rfl)
#print axioms assembleExact
#print axioms ruleShape
end PALogic.Spec.PA.Certificate.NumericalCheck
