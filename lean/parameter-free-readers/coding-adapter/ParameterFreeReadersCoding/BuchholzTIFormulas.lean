import ParameterFreeReaders.BuchholzInduction
import ParameterFreeReadersCoding.InductionProofs

namespace ParameterFreeReaders.ObjectID
open Buchholz

/-- Literal first-order finite-cut domain formulas, with exactly
the first m row names. -/
def RNFormula (m k : Nat) : Formula :=
  (legalAtom (.var 0)).conj ((priorRows m).conj
    (ltAtom (.var 0) (.lit (code (B m k)))))

def finiteCutFormula (m k : Nat) : Formula :=
  (legalAtom (.var 0)).conj (ltAtom (.var 0) (.lit (code (D 0 (B m k)))))

def allRowsConclusion : Nat → Formula
  | 0 => Formula.top
  | n+1 => (allRowsConclusion n).conj
      (.imp (OAtom n (.var 0)) (rowAtom n (.var 0)))

theorem RNFormulaExact (V : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (m k : Nat) :
    Holds (arithmeticModel V) ν (RNFormula m k) ↔ RN V m k (uncode (ν 0)) := by
  unfold RNFormula RN
  rw [holdsConj,holdsConj,holdsLegal,priorRowsExact,holdsLT,Argument.denote,Argument.denote,uncode_code]
  exact and_assoc.symm

theorem finiteCutFormulaExact (V : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (m k : Nat) :
    Holds (arithmeticModel V) ν (finiteCutFormula m k) ↔
      Legal (uncode (ν 0)) ∧ LT (uncode (ν 0)) (D 0 (B m k)) := by
  unfold finiteCutFormula
  rw [holdsConj,holdsLegal,holdsLT,Argument.denote,Argument.denote,uncode_code]

theorem allRowsConclusionExact (V : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (m : Nat) :
    Holds (arithmeticModel V) ν (allRowsConclusion m) ↔
      ∀ i, i<m → O i (uncode (ν 0)) → V i (uncode (ν 0)) := by
  induction m with
  | zero => simp [allRowsConclusion,Formula.top,Holds]
  | succ m ih =>
    rw [allRowsConclusion,holdsConj,ih]
    change (_ ∧ (Holds (arithmeticModel V) ν (OAtom m (.var 0)) →
      Holds (arithmeticModel V) ν (rowAtom m (.var 0)))) ↔ _
    rw [holdsO,holdsRow]
    constructor
    · intro h i hi ho
      by_cases hlt : i<m
      · exact h.1 i hlt ho
      · have he : i=m := by omega
        subst i
        exact h.2 ho
    · intro h
      exact ⟨fun i hi => h i (by omega),h m (by omega)⟩

theorem RNFormulaAvoid (m k : Nat) : AvoidFrom m (RNFormula m k) :=
  avoidConj (by unfold legalAtom; change 0<m+4; omega)
    (avoidConj (priorRowsAvoid m) (by unfold ltAtom; change 3<m+4; omega))

theorem finiteCutFormulaAvoid (m k n : Nat) : AvoidFrom n (finiteCutFormula m k) :=
  avoidConj (by unfold legalAtom; change 0<n+4; omega)
    (by unfold ltAtom; change 3<n+4; omega)

theorem allRowsConclusionAvoid (m : Nat) : AvoidFrom m (allRowsConclusion m) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    apply avoidConj
    · exact avoidMono (Nat.le_succ _) ih
    · constructor
      · unfold OAtom; change 1<m+1+4; omega
      · unfold rowAtom rowSymbol; change m+4<m+1+4; omega

def encodedPredicate (V : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (Q : Formula) (t : Buchholz.Term) : Prop :=
  Holds (arithmeticModel V) (extend (code t) ν) Q

theorem encodedPredicateExact (V : Nat → Buchholz.Term → Prop) (ν : Nat → Nat)
    (Q : Formula) (n : Nat) :
    encodedPredicate V ν Q (uncode n) ↔ Holds (arithmeticModel V) (extend n ν) Q := by
  rw [encodedPredicate,code_uncode]

theorem predecessorExact (V : Nat → Buchholz.Term → Prop) (ν : Nat → Nat)
    (M Q : Formula) (n : Nat) :
    Holds (arithmeticModel V) (extend n ν) (predecessors M orderTemplate Q) ↔
      ∀ u, LT u (uncode n) → encodedPredicate V ν M u → encodedPredicate V ν Q u := by
  unfold predecessors
  change (∀ a, Holds (arithmeticModel V) (extend a (extend n ν)) orderTemplate →
    Holds (arithmeticModel V) (extend a (extend n ν)) (underY M) →
    Holds (arithmeticModel V) (extend a (extend n ν)) (underY Q)) ↔ _
  have h (a : Nat) : extend a (extend n ν) ∘ liftRen Nat.succ=extend a ν := by
    funext i; cases i <;> rfl
  simp only [orderTemplate,holdsLT,Argument.denote,extend,underY,holdsRename]
  constructor
  · intro hp u hu hm
    have ha := hp (code u)
    rw [uncode_code,h] at ha
    exact ha hu hm
  · intro hp a hu hm
    rw [h] at hm ⊢
    exact hp (uncode a) hu ((encodedPredicateExact V ν M a).mpr hm)
      |> (encodedPredicateExact V ν Q a).mp

theorem transfiniteFormulaExact (V : Nat → Buchholz.Term → Prop) (ν : Nat → Nat) (M Q : Formula) :
    Holds (arithmeticModel V) ν (transfinite M orderTemplate Q) ↔
      TI (encodedPredicate V ν M) LT (encodedPredicate V ν Q) := by
  unfold transfinite TI
  change ((∀ n, Holds (arithmeticModel V) (extend n ν) M →
    Holds (arithmeticModel V) (extend n ν) (predecessors M orderTemplate Q) →
    Holds (arithmeticModel V) (extend n ν) Q) →
    ∀ n, Holds (arithmeticModel V) (extend n ν) M → Holds (arithmeticModel V) (extend n ν) Q) ↔ _
  simp only [predecessorExact]
  constructor
  · intro h hp t ht
    apply h _ _ ht
    intro n hM hQ
    exact (encodedPredicateExact V ν Q n).mp (hp (uncode n)
      ((encodedPredicateExact V ν M n).mpr hM) hQ)
  · intro h hp n hn
    apply (encodedPredicateExact V ν Q n).mp
    apply h _ _ ((encodedPredicateExact V ν M n).mpr hn)
    intro t ht ih
    exact hp (code t) ht (by simpa [uncode_code] using ih)

/-- The exact literal finite-cut induction formula is true under
any interpretation satisfying the first m row axioms. This connects
the mathematical schema to its actual formula coding, without falsely
claiming an object-theory derivation from standard-model truth. -/
theorem finiteCutFormulaTITruth {V m} (A : RowAxioms V m) (k : Nat) (hm : 0<m)
    (Q : Formula) (ν : Nat → Nat) :
    Holds (arithmeticModel V) ν (transfinite (finiteCutFormula m k) orderTemplate Q) := by
  apply (transfiniteFormulaExact V ν _ Q).mpr
  have h : encodedPredicate V ν (finiteCutFormula m k) =
      (fun t => Legal t ∧ LT t (D 0 (B m k))) := by
    funext t
    apply propext
    unfold encodedPredicate
    rw [finiteCutFormulaExact]
    simp [extend,uncode_code]
  rw [h]
  exact Buchholz.finiteCutTI A k hm _

#print axioms RNFormulaExact
#print axioms allRowsConclusionAvoid
#print axioms transfiniteFormulaExact
#print axioms finiteCutFormulaTITruth

end ParameterFreeReaders.ObjectID
