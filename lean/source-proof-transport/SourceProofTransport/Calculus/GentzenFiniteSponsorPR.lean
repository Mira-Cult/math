import GradedClocks.Internal.AperturePrimitive
import GradedClocks.Internal.ApertureBatch
import GradedClocks.Internal.AperturePointers
import GradedClocks.Internal.AperturePR

/-! Finite-level sponsor coefficient order with a reflected public PR
comparator. This checks arithmetic debit, not receiver authority. -/
namespace Aperture.Gentzen.FiniteSponsor
open Aperture.Bridge Aperture.Batch Aperture.Code

inductive Counts : Nat → Type where
  | zero : Counts 0
  | snoc {h : Nat} (lower : Counts h) (top : Nat) : Counts (h+1)

def topPair : {h : Nat} → Counts (h+1) → Nat × Counts h
  | _, .snoc lower top => (top, lower)

def Less : {h : Nat} → Counts h → Counts h → Prop
  | 0, .zero, .zero => False
  | _+1, .snoc y a, .snoc x b => a < b ∨ a = b ∧ Less y x

def lessB : {h : Nat} → Counts h → Counts h → Bool
  | 0, .zero, .zero => false
  | _+1, .snoc y a, .snoc x b => if a = b then lessB y x else decide (a < b)

theorem lessB_reflect {h : Nat} (y x : Counts h) :
    lessB y x = true ↔ Less y x := by
  induction h with
  | zero => cases y; cases x; simp [lessB, Less]
  | succ h ih =>
    cases y with
    | snoc y a =>
      cases x with
      | snoc x b =>
        by_cases e : a = b
        · subst b
          simp [lessB, Less, ih]
        · simp [lessB, Less, e]

theorem coefficientWF (h : Nat) : WellFounded (@Less h) := by
  induction h with
  | zero =>
    constructor
    intro x
    cases x
    constructor
    intro y h
    cases y
    exact False.elim h
  | succ h ih =>
    let lo : WellFoundedRelation (Counts h) := ⟨Less, ih⟩
    apply Subrelation.wf _ (InvImage.wf (@topPair h) (Prod.lex Nat.lt_wfRel lo).wf)
    intro y x e
    cases y
    cases x
    exact Prod.lex_def.mpr e

def add : {h : Nat} → Counts h → Counts h → Counts h
  | 0, .zero, .zero => .zero
  | _+1, .snoc x a, .snoc y b => .snoc (add x y) (a + b)

inductive Replacement : {h : Nat} → Counts h → Counts h → Prop where
  | mark {h a b : Nat} {x y : Counts h} : a < b → Replacement (.snoc y a) (.snoc x b)
  | keep {h n : Nat} {x y : Counts h} : Replacement y x →
      Replacement (.snoc y n) (.snoc x n)

theorem replacementDrops {h : Nat} {y x : Counts h} (e : Replacement y x) :
    Less y x := by
  induction e with
  | mark h => exact Or.inl h
  | keep _ ih => exact Or.inr ⟨rfl, ih⟩

theorem spendOne {h : Nat} (prior children : Counts h) (held : Nat) :
    Replacement (.snoc (add prior children) held) (.snoc prior (held+1)) :=
  .mark (Nat.lt_succ_self held)

def packCounts : {h : Nat} → Counts h → Nat
  | 0, .zero => 0
  | _+1, .snoc c n => encode n (packCounts c)

def unpackCounts : (h : Nat) → Nat → Counts h
  | 0, _ => .zero
  | h+1, n => .snoc (unpackCounts h (decode n).2) (decode n).1

theorem unpackPack {h : Nat} (c : Counts h) :
    unpackCounts h (packCounts c) = c := by
  induction c with
  | zero => rfl
  | snoc c n ih => simp [packCounts, unpackCounts, decoded, ih]

def yArg : PR 2 := .proj (0 : Fin 2)
def xArg : PR 2 := .proj (1 : Fin 2)

def coefficientPR : Nat → PR 2
  | 0 => .zero
  | h+1 => eqIf (one first yArg) (one first xArg)
      (two (coefficientPR h) (one second yArg) (one second xArg))
      (ltIf (one first yArg) (one first xArg) (inc .zero) .zero)

private theorem runCoefficientStep (h y x : Nat) :
    test (coefficientPR (h+1)) y x =
      if (decode y).1 = (decode x).1 then
        test (coefficientPR h) (decode y).2 (decode x).2
      else if (decode y).1 < (decode x).1 then 1 else 0 := by
  simp only [test, coefficientPR, yArg, xArg, runEq, runLt, runTwo, runOne,
    runFirst, runSecond, runInc, PR.eval] <;> rfl

theorem coefficientPR_reflect (h y x : Nat) :
    test (coefficientPR h) y x = 1 ↔ Less (unpackCounts h y) (unpackCounts h x) := by
  induction h generalizing y x with
  | zero => simp [test, coefficientPR, PR.eval, unpackCounts, Less]
  | succ h ih =>
    rw [runCoefficientStep]
    by_cases e : (decode y).1 = (decode x).1
    · simpa [e, unpackCounts, Less] using ih (decode y).2 (decode x).2
    · simp [e, unpackCounts, Less]

theorem coefficientPacked_reflect {h : Nat} (y x : Counts h) :
    test (coefficientPR h) (packCounts y) (packCounts x) = 1 ↔ Less y x := by
  rw [coefficientPR_reflect, unpackPack, unpackPack]

theorem replacementPR {h : Nat} {y x : Counts h} (e : Replacement y x) :
    test (coefficientPR h) (packCounts y) (packCounts x) = 1 :=
  (coefficientPacked_reflect y x).mpr (replacementDrops e)

def productPR (old : PR 2) (h : Nat) : PR 2 :=
  eqIf (one first yArg) (one first xArg)
    (two (coefficientPR h) (one second yArg) (one second xArg))
    (two old (one first yArg) (one first xArg))

theorem productPR_eval (old : PR 2) (h y x : Nat) :
    test (productPR old h) y x =
      if (decode y).1 = (decode x).1 then
        test (coefficientPR h) (decode y).2 (decode x).2
      else test old (decode y).1 (decode x).1 := by
  simp only [test, productPR, yArg, xArg, runEq, runTwo, runOne, runFirst,
    runSecond, PR.eval] <;> rfl

theorem productPR_reflect (old : PR 2) (h y x : Nat) :
    test (productPR old h) y x = 1 ↔
      ((decode y).1 = (decode x).1 ∧
        Less (unpackCounts h (decode y).2) (unpackCounts h (decode x).2)) ∨
      ((decode y).1 ≠ (decode x).1 ∧ test old (decode y).1 (decode x).1 = 1) := by
  rw [productPR_eval]
  by_cases e : (decode y).1 = (decode x).1
  · simp [e, coefficientPR_reflect]
  · simp [e]

theorem productPR_WF (old : PR 2) (h : Nat)
    (w : WellFounded (fun y x => test old y x = 1)) :
    WellFounded (fun y x => test (productPR old h) y x = 1) := by
  let hi : WellFoundedRelation Nat := ⟨fun y x => test old y x = 1, w⟩
  let lo : WellFoundedRelation (Counts h) := ⟨Less, coefficientWF h⟩
  let view := fun n : Nat => ((decode n).1, unpackCounts h (decode n).2)
  apply Subrelation.wf _ (InvImage.wf view (Prod.lex hi lo).wf)
  intro y x e
  apply Prod.lex_def.mpr
  rcases (productPR_reflect old h y x).mp e with h | h
  · exact Or.inr h
  · exact Or.inl h.2

theorem productSameOld (old : PR 2) (a : Nat) {h : Nat} {y x : Counts h}
    (e : Replacement y x) :
    test (productPR old h) (encode a (packCounts y)) (encode a (packCounts x)) = 1 := by
  rw [productPR_eval]
  simpa [decoded] using replacementPR e

theorem productOldDrops (old : PR 2) {b a : Nat} (e : test old b a = 1)
    (different : b ≠ a) {h : Nat} (y x : Counts h) :
    test (productPR old h) (encode b (packCounts y)) (encode a (packCounts x)) = 1 := by
  rw [productPR_eval]
  simpa [decoded, different] using e

def twoLevel (hi lo : Nat) : Counts 2 := .snoc (.snoc .zero lo) hi

theorem twoLevelBurst (held low extra : Nat) :
    test (coefficientPR 2) (packCounts (twoLevel held (low+extra)))
      (packCounts (twoLevel (held+1) low)) = 1 := by
  apply replacementPR
  exact .mark (Nat.lt_succ_self held)

theorem sameLevelMintRejected (low extra : Nat) :
    test (coefficientPR 2) (packCounts (twoLevel 2 low))
      (packCounts (twoLevel 1 (low+extra))) = 0 := by
  rw [runCoefficientStep]
  simp [packCounts, twoLevel, decoded]

#print axioms coefficientPR_reflect
#print axioms replacementPR
#print axioms productPR_reflect
#print axioms productPR_WF
#print axioms productSameOld
#print axioms productOldDrops
#print axioms twoLevelBurst
#print axioms sameLevelMintRejected
end Aperture.Gentzen.FiniteSponsor
