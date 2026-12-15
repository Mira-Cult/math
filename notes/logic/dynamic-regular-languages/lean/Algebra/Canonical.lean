module

public import Algebra.Order
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Pi

/-!
The syntactic ordered monoid of a language with upward acceptance.
Both contexts range over every word, including the empty word.
-/

@[expose] public section

namespace UnaryDyn

variable {α : Type}

/-- Contextual implication on words before passing to the quotient. -/
def ContextLE (L : Language α) (x y : List α) : Prop :=
  ∀ l r : List α, l ++ x ++ r ∈ L → l ++ y ++ r ∈ L

namespace ContextLE

variable {L : Language α} {x y u v : List α}

theorem refl (L : Language α) (x : List α) : ContextLE L x x := fun _ _ h => h

theorem trans (h : ContextLE L x y) (k : ContextLE L y v) : ContextLE L x v :=
  fun l r hx => k l r (h l r hx)

theorem append (h : ContextLE L x y) (k : ContextLE L u v) :
    ContextLE L (x ++ u) (y ++ v) := by
  intro l r hx
  have hy : l ++ y ++ u ++ r ∈ L := by
    rw [List.append_assoc (l ++ y)]
    apply h
    simpa only [List.append_assoc] using hx
  rw [← List.append_assoc l y v]
  exact k (l ++ y) r hy

end ContextLE

/-- Indistinguishability in every left and right context. -/
def synSetoid (L : Language α) : Setoid (List α) where
  r x y := ContextLE L x y ∧ ContextLE L y x
  iseqv := ⟨fun x => ⟨ContextLE.refl L x, ContextLE.refl L x⟩,
    fun h => ⟨h.2, h.1⟩, fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

def Syntactic (L : Language α) : Type := Quotient (synSetoid L)

/-- The canonical class of a word. -/
def synClass (L : Language α) (w : List α) : Syntactic L :=
  Quotient.mk (synSetoid L) w

theorem synClass_surjective (L : Language α) : Function.Surjective (synClass L) :=
  Quotient.mk_surjective

theorem synClass_eq (L : Language α) (x y : List α) :
    synClass L x = synClass L y ↔ ContextLE L x y ∧ ContextLE L y x :=
  Quotient.eq

def synMul (L : Language α) : Syntactic L → Syntactic L → Syntactic L :=
  Quotient.lift₂ (s₁ := synSetoid L) (s₂ := synSetoid L)
    (fun x y => synClass L (x ++ y))
    (fun _ _ _ _ h k => (synClass_eq L _ _).mpr
      ⟨h.1.append k.1, h.2.append k.2⟩)

def synLE (L : Language α) : Syntactic L → Syntactic L → Prop :=
  Quotient.lift₂ (s₁ := synSetoid L) (s₂ := synSetoid L) (ContextLE L)
    (fun _ _ _ _ h k => propext
      ⟨fun e => h.2.trans (e.trans k.1), fun e => h.1.trans (e.trans k.2)⟩)

instance (L : Language α) : Monoid (Syntactic L) where
  one := synClass L []
  mul := synMul L
  one_mul x := by
    obtain ⟨x, rfl⟩ := synClass_surjective L x
    rfl
  mul_one x := by
    obtain ⟨x, rfl⟩ := synClass_surjective L x
    exact congrArg (synClass L) (List.append_nil x)
  mul_assoc x y z := by
    obtain ⟨x, rfl⟩ := synClass_surjective L x
    obtain ⟨y, rfl⟩ := synClass_surjective L y
    obtain ⟨z, rfl⟩ := synClass_surjective L z
    exact congrArg (synClass L) (List.append_assoc x y z)

instance (L : Language α) : PartialOrder (Syntactic L) where
  le := synLE L
  le_refl x := by
    obtain ⟨x, rfl⟩ := synClass_surjective L x
    exact ContextLE.refl L x
  le_trans x y z := by
    obtain ⟨x, rfl⟩ := synClass_surjective L x
    obtain ⟨y, rfl⟩ := synClass_surjective L y
    obtain ⟨z, rfl⟩ := synClass_surjective L z
    exact ContextLE.trans
  le_antisymm x y := by
    obtain ⟨x, rfl⟩ := synClass_surjective L x
    obtain ⟨y, rfl⟩ := synClass_surjective L y
    exact fun h k => (synClass_eq L x y).mpr ⟨h, k⟩

theorem synClass_mul (L : Language α) (x y : List α) :
    synClass L x * synClass L y = synClass L (x ++ y) := rfl

theorem synClass_le (L : Language α) (x y : List α) :
    synClass L x ≤ synClass L y ↔ ContextLE L x y := Iff.rfl

/-- Multiplication is order preserving in both arguments. -/
theorem syntactic_mul_mono {L : Language α} {x y u v : Syntactic L}
    (h : x ≤ y) (k : u ≤ v) : x * u ≤ y * v := by
  obtain ⟨x, rfl⟩ := synClass_surjective L x
  obtain ⟨y, rfl⟩ := synClass_surjective L y
  obtain ⟨u, rfl⟩ := synClass_surjective L u
  obtain ⟨v, rfl⟩ := synClass_surjective L v
  exact ContextLE.append ((synClass_le L _ _).mp h) ((synClass_le L _ _).mp k)

def synLetter (L : Language α) (a : α) : Syntactic L := synClass L [a]

theorem letterProd_synLetter (L : Language α) (w : List α) :
    letterProd (synLetter L) w = synClass L w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change synLetter L a * letterProd (synLetter L) w = synClass L (a :: w)
    rw [ih]
    rfl

theorem synLetter_spec (L : Language α) : SyntacticMap (synLetter L) L := by
  constructor
  · rw [show letterProd (synLetter L) = synClass L from funext (letterProd_synLetter L)]
    exact synClass_surjective L
  · intro u v
    rw [letterProd_synLetter, letterProd_synLetter]
    rfl

/-- Identical DFA transformations give equal syntactic classes. -/
theorem synClass_of_eval_eq {Q : Type} (M : DFA α Q) {x y : List α}
    (h : ∀ q, M.evalFrom q x = M.evalFrom q y) :
    synClass M.accepts x = synClass M.accepts y := by
  have he (l r : List α) : l ++ x ++ r ∈ M.accepts ↔ l ++ y ++ r ∈ M.accepts := by
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, h]
  exact (synClass_eq _ _ _).mpr ⟨fun l r => (he l r).mp, fun l r => (he l r).mpr⟩

/-- Choose one representative per class. Its transformation on the finite
state set determines that class, hence the quotient is finite. -/
theorem syntactic_finite {L : Language α} (h : L.IsRegular) : Finite (Syntactic L) := by
  classical
  obtain ⟨Q, _, M, rfl⟩ := h
  let repr := Function.surjInv (synClass_surjective M.accepts)
  apply Finite.of_injective (fun x q => M.evalFrom q (repr x))
  intro x y hxy
  have he := synClass_of_eval_eq M (x := repr x) (y := repr y) (congrFun hxy)
  simpa only [repr, Function.surjInv_eq] using he

end UnaryDyn
