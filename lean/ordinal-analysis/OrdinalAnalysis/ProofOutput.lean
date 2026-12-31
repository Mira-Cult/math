import OrdinalAnalysis.Strategies

set_option autoImplicit false
namespace OrdinalAnalysis.ProofOutput
universe u

/-- Numeral-instance and logical rules needed by a cell-only certificate.
The existential operation packages a fixed displayed numeral family; it
is a semantic interface, not an assertion that arbitrary host families
are encodable in an object arithmetic. -/
structure CellCalculus (lt : Nat→Nat→Prop) where
  Formula : Type u
  derives : List Formula→Formula→Prop
  cell : Nat→Nat→Formula
  negative : Nat→Nat→Formula
  conj : Formula→Formula→Formula
  existsNumeral : (Nat→Formula)→Formula
  truth : (Nat→Nat→Prop)→Formula→Prop
  cellTruth : ∀ X i x, truth X (cell i x) ↔ X i x
  negativeTruth : ∀ X y x, truth X (negative y x) ↔ ¬lt y x
  conjTruth : ∀ X A B, truth X (conj A B) ↔ truth X A ∧ truth X B
  existsTruth : ∀ X F, truth X (existsNumeral F) ↔ ∃ n, truth X (F n)
  sound : ∀ Γ A, derives Γ A → ∀ X, (∀ B∈Γ, truth X B) → truth X A
  hypothesis : ∀ Γ A, A∈Γ → derives Γ A
  groundNegative : ∀ Γ y x, ¬lt y x → derives Γ (negative y x)
  conjIntro : ∀ Γ A B, derives Γ A → derives Γ B → derives Γ (conj A B)
  numeralIntro : ∀ Γ F n, derives Γ (F n) → derives Γ (existsNumeral F)

variable {lt : Nat→Nat→Prop} (C : CellCalculus lt)

def cells (H : List (Nat×Nat)) : List C.Formula := H.map fun p=> C.cell p.1 p.2

def answer : C.Formula :=
  C.existsNumeral fun i=>C.existsNumeral fun x=>C.existsNumeral fun y=>
    C.conj (C.cell i x) (C.conj (C.cell (i+1) y) (C.negative y x))

def witnessedFailure (H : List (Nat×Nat)) : Prop :=
  ∃ i x y, (i,x)∈H ∧ (i+1,y)∈H ∧ ¬lt y x

theorem answerTruth (X : Nat→Nat→Prop) :
    C.truth X (answer C) ↔ ∃ i x y, X i x ∧ X (i+1) y ∧ ¬lt y x := by
  simp only [answer,C.existsTruth,C.conjTruth,C.cellTruth,C.negativeTruth]

/-- No consistency assumption on the finite list of cells, and no
assumption of totality/functionality on X. The finite interpretation
of X supplies necessity; three numeral introductions supply sufficiency. -/
theorem finiteSupport (H : List (Nat×Nat)) :
    C.derives (cells C H) (answer C) ↔ witnessedFailure (lt:=lt) H := by
  constructor
  · intro d
    have tr := C.sound _ _ d (fun i x=>(i,x)∈H) (by
      intro A ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact (C.cellTruth _ _ _).mpr (by simpa using hp))
    exact (answerTruth C _).mp tr
  · rintro ⟨i,x,y,hi,hj,bad⟩
    let Γ := cells C H
    have a : C.derives Γ (C.cell i x) :=
      C.hypothesis _ _ (List.mem_map.mpr ⟨(i,x),hi,rfl⟩)
    have b : C.derives Γ (C.cell (i+1) y) :=
      C.hypothesis _ _ (List.mem_map.mpr ⟨(i+1,y),hj,rfl⟩)
    have c := C.groundNegative Γ y x bad
    have d := C.conjIntro Γ _ _ a (C.conjIntro Γ _ _ b c)
    exact C.numeralIntro Γ _ i (C.numeralIntro Γ _ x (C.numeralIntro Γ _ y d))

theorem outputCorrect (H : List (Nat×Nat)) (f : Nat→Nat)
    (observed : ∀ i x, (i,x)∈H → f i=x)
    (proof : C.derives (cells C H) (answer C)) :
    ∃ i, ¬lt (f (i+1)) (f i) := by
  obtain ⟨i,x,y,hi,hj,bad⟩ := (finiteSupport C H).mp proof
  exact ⟨i,by rwa [observed i x hi,observed (i+1) y hj]⟩

#print axioms finiteSupport
#print axioms outputCorrect
end OrdinalAnalysis.ProofOutput
