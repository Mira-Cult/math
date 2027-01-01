import OrdinalAnalysisAdaptersACA0WOP436.UniformOmegaExponentFormula

set_option autoImplicit false
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Indexed
open Aperture.Bridge Aperture.Code Aperture.KB
open PALogic.Spec.PA
open ParameterFreeReaders.PackedWords
variable {U : Type} (M : U → Nat → Prop) (s : IndexEnv U)
def wordLength (w : Nat) := (unpack w).length
def wordEntry (i w : Nat) := ((unpack w).drop i).headD 0
theorem lenExact {n : Nat} (w : PR n) (xs : Fin n → Nat) :
    (len w).eval xs = wordLength (w.eval xs) := by
  rw [len,runOne,wordLength]
  conv => lhs; rw [← pack_unpack (w.eval xs)]
  exact lengthExact _
theorem elemExact {n : Nat} (i w : PR n) (xs : Fin n → Nat) :
    (elem i w).eval xs = wordEntry (i.eval xs) (w.eval xs) := by
  rw [elem,runHd,runTwo,wordEntry]
  conv => lhs; rw [← pack_unpack (w.eval xs),dropCode]
  cases (unpack (w.eval xs)).drop (i.eval xs) <;> simp [pack,Aperture.Batch.decoded,Aperture.Batch.decode]

@[simp] theorem eqMeaning {n : Nat} (x y : PR n) (xs : Fin n → Nat) :
    (eqR x y).holds M s xs ↔ x.eval xs = y.eval xs := by
  simp [eqR,Relation.holds,runEq,runConstant,PR.eval]
@[simp] theorem ltMeaning {n : Nat} (x y : PR n) (xs : Fin n → Nat) :
    (ltR x y).holds M s xs ↔ x.eval xs < y.eval xs := by
  simp [ltR,Relation.holds,runLt,runConstant,PR.eval]
@[simp] theorem inDMeaning {n : Nat} (x : PR n) (xs : Fin n → Nat) :
    (inD x).holds M s xs ↔ M (s 1) (x.eval xs) := Iff.rfl
@[simp] theorem lessXMeaning {n : Nat} (x y : PR n) (xs : Fin n → Nat) :
    (lessX x y).holds M s xs ↔ M (s 2) (Aperture.Batch.encode (x.eval xs) (y.eval xs)) := by
  simp [lessX,Relation.holds,runPair]
@[simp] theorem andMeaning {n : Nat} (p q : Relation n) (xs : Fin n → Nat) :
    (Relation.and p q).holds M s xs ↔ p.holds M s xs ∧ q.holds M s xs := by
  classical
  simp [Relation.and, Relation.holds]
@[simp] theorem orMeaning {n : Nat} (p q : Relation n) (xs : Fin n → Nat) :
    (orR p q).holds M s xs ↔ p.holds M s xs ∨ q.holds M s xs := by
  classical
  simp only [orR,Relation.holds]
  exact ⟨fun h => (Classical.em (p.holds M s xs)).elim Or.inl (fun hn => Or.inr (h hn)),
    fun h hn => h.elim (fun hp => False.elim (hn hp)) id⟩
@[simp] theorem exMeaning {n : Nat} (p : Relation (n+1)) (xs : Fin n → Nat) :
    (Relation.ex p).holds M s xs ↔ ∃ v, p.holds M s (cons v xs) := by
  classical
  simp [Relation.ex,Relation.holds]
def validMeaning (w : Nat) : Prop :=
  (∀ i, i < wordLength w → M (s 1) (wordEntry i w)) ∧
  ∀ i j, i < j → j < wordLength w →
    wordEntry j w = wordEntry i w ∨
      M (s 2) (Aperture.Batch.encode (wordEntry j w) (wordEntry i w))
def lessMeaning (u v : Nat) : Prop :=
  (wordLength u < wordLength v ∧ ∀ i, i < wordLength u → wordEntry i u = wordEntry i v) ∨
  ∃ j, j < wordLength u ∧ j < wordLength v ∧
    M (s 2) (Aperture.Batch.encode (wordEntry j u) (wordEntry j v)) ∧
      ∀ i, i < j → wordEntry i u = wordEntry i v
theorem validExact (w : Nat) :
    validWord.holds M s (cons w Fin.elim0) ↔ validMeaning M s w := by
  classical
  simp only [validWord,validMeaning,andMeaning,Relation.holds,ltMeaning,inDMeaning,leX,orMeaning,eqMeaning,lessXMeaning,lenExact,elemExact,PR.eval,cons,Fin.cases_zero]
  change ((∀ i, i < wordLength w → M (s 1) (wordEntry i w)) ∧
    ∀ i j, i < j ∧ j < wordLength w → wordEntry j w = wordEntry i w ∨
      M (s 2) (Aperture.Batch.encode (wordEntry j w) (wordEntry i w))) ↔ _
  simp only [and_imp]
theorem lessExact (u v : Nat) :
    wordLess.holds M s (cons u (cons v Fin.elim0)) ↔ lessMeaning M s u v := by
  classical
  simp only [wordLess,properPrefix,firstDifference,lessMeaning,orMeaning,andMeaning,exMeaning,Relation.holds,ltMeaning,eqMeaning,lessXMeaning,lenExact,elemExact,PR.eval,cons,Fin.cases_zero]
  rfl
#print axioms validExact
#print axioms lessExact
end L2Logic.OmegaExponent
