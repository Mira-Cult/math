import ParameterFreeReaders.BuchholzIDPrenex

/-! Semantic correctness of the actual prenex transformation in any
nonempty first-order interpretation of the NNF language. Only the
logical interpretation clauses are used; arithmetic and row predicates
can have arbitrary interpretations. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Prenex

universe u
def bindEnv {M : Type u} (x : M) (ρ : Nat→M) : Nat→M
  | 0 => x
  | n+1 => ρ n

theorem bindShift {M : Type u} (x : M) (ρ : Nat→M) :
    bindEnv x ρ ∘ Nat.succ = ρ := rfl

def semConnect (c : Bool) (P Q : Prop) : Prop :=
  if c then P ∧ Q else P ∨ Q

def semQuant {M : Type u} (q : Bool) (P : M→Prop) : Prop :=
  if q then ∀ x,P x else ∃ x,P x

theorem semQuantCongr {M : Type u} (q : Bool) {P Q : M→Prop}
    (h : ∀ x,P x↔Q x) : semQuant q P↔semQuant q Q := by
  cases q
  · exact exists_congr h
  · exact forall_congr' h

theorem semQuantRight {M : Type u} (w : M) (c q : Bool)
    (P : Prop) (Q : M→Prop) :
    semQuant q (fun x=>semConnect c P (Q x)) ↔
      semConnect c P (semQuant q Q) := by
  classical
  letI : Nonempty M := ⟨w⟩
  by_cases h : P <;> cases c <;> cases q <;> simp [semQuant,semConnect,h]

theorem semQuantLeft {M : Type u} (w : M) (c q : Bool)
    (P : M→Prop) (Q : Prop) :
    semQuant q (fun x=>semConnect c (P x) Q) ↔
      semConnect c (semQuant q P) Q := by
  classical
  letI : Nonempty M := ⟨w⟩
  by_cases h : Q <;> cases c <;> cases q <;> simp [semQuant,semConnect,h]

/-- The ordinary logical evaluation laws. There is no restriction on
the numerical carrier or on the semantic interpretation of atoms. -/
structure Semantics (M : Type u) where
  witness : M
  holds : Formula→(Nat→M)→Prop
  conjunction : ∀ a b ρ, holds (.conj a b) ρ ↔ holds a ρ ∧ holds b ρ
  disjunction : ∀ a b ρ, holds (.disj a b) ρ ↔ holds a ρ ∨ holds b ρ
  universal : ∀ a ρ, holds (.all a) ρ ↔ ∀ x,holds a (bindEnv x ρ)
  existential : ∀ a ρ, holds (.ex a) ρ ↔ ∃ x,holds a (bindEnv x ρ)
  renameLaw : ∀ a f ρ, holds (a.rename f) ρ ↔ holds a (ρ∘f)

variable {M : Type u} (E : Semantics M)

theorem Semantics.evalConnect (c : Bool) (a b : Formula) (ρ : Nat→M) :
    E.holds (connect c a b) ρ↔semConnect c (E.holds a ρ) (E.holds b ρ) := by
  cases c
  · exact E.disjunction a b ρ
  · exact E.conjunction a b ρ

theorem Semantics.evalQuant (q : Bool) (a : Formula) (ρ : Nat→M) :
    E.holds (quant q a) ρ ↔ semQuant q (fun x=>E.holds a (bindEnv x ρ)) := by
  cases q
  · exact E.existential a ρ
  · exact E.universal a ρ

theorem rightMergeSound (c : Bool) (a b : Formula) (qs : List Bool) (ρ : Nat→M) :
    E.holds (rightMerge c a qs b).formula ρ ↔ E.holds (connect c a (quantify qs b)) ρ := by
  induction qs generalizing a ρ with
  | nil => exact Iff.rfl
  | cons q qs ih =>
    change E.holds (quant q (rightMerge c (a.rename Nat.succ) qs b).formula) ρ
      ↔ E.holds (connect c a (quant q (quantify qs b))) ρ
    rw [E.evalQuant,E.evalConnect,E.evalQuant]
    apply (semQuantCongr q (fun x=>?_)).trans
      (semQuantRight E.witness c q (E.holds a ρ) (fun x=>E.holds (quantify qs b) (bindEnv x ρ)))
    rw [ih,E.evalConnect,E.renameLaw,bindShift]

theorem mergeSound (c : Bool) (qs : List Bool) (a : Formula) (p : Form) (ρ : Nat→M) :
    E.holds (merge c qs a p).formula ρ ↔ E.holds (connect c (quantify qs a) p.formula) ρ := by
  induction qs generalizing p ρ with
  | nil => exact rightMergeSound E c a p.matrix p.quantifiers ρ
  | cons q qs ih =>
    change E.holds (quant q (merge c qs a (p.rename Nat.succ)).formula) ρ
      ↔ E.holds (connect c (quant q (quantify qs a)) p.formula) ρ
    rw [E.evalQuant,E.evalConnect,E.evalQuant]
    apply (semQuantCongr q (fun x=>?_)).trans
      (semQuantLeft E.witness c q (fun x=>E.holds (quantify qs a) (bindEnv x ρ)) (E.holds p.formula ρ))
    rw [ih,E.evalConnect,Form.renameFormula,E.renameLaw,bindShift]

theorem convertSound (a : Formula) (ρ : Nat→M) :
    E.holds (convert a).formula ρ ↔ E.holds a ρ := by
  induction a generalizing ρ with
  | arith | row => exact Iff.rfl
  | conj a b ha hb =>
    rw [convert,mergeSound,E.evalConnect,E.conjunction]
    change E.holds (convert a).formula ρ ∧ E.holds (convert b).formula ρ ↔ _
    rw [ha,hb]
  | disj a b ha hb =>
    rw [convert,mergeSound,E.evalConnect,E.disjunction]
    change E.holds (convert a).formula ρ ∨ E.holds (convert b).formula ρ ↔ _
    rw [ha,hb]
  | all a h =>
    rw [convert,Form.consFormula,E.evalQuant,E.universal]
    exact forall_congr' fun x=>h _
  | ex a h =>
    rw [convert,Form.consFormula,E.evalQuant,E.existential]
    exact exists_congr fun x=>h _

#print axioms convertSound
#print axioms convertQF
#print axioms convertFree
end ParameterFreeReaders.Buchholz.ID.Prenex
