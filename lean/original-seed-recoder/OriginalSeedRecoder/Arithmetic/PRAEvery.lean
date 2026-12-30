import OriginalSeedRecoder.Arithmetic.PRARows

/-!
A bounded validator in arbitrary PRA models. On rejection its value is one
plus the first failing index. In particular it does not need induction on
the formula 'all earlier rows passed'; that formula is a consequence.
-/
namespace Aperture.PRA.Rows
open Bridge Exec

variable {M : Type} [Ops M] [Model M] {x y i j n w : M}

def scan (t : PR 2) : PR 2 := .recN .zero
  (Code.chooseZero (.proj 0)
    (Code.eqIf (Code.two t (.proj 1) (.proj 2)) (Code.constant 1) .zero (Code.inc (.proj 1)))
    (.proj 0))

theorem scanZ (t : PR 2) (x : M) : at2 (scan t) Z x = Z := by
  unfold at2 scan
  rw [Equations.recZ,Equations.zero]

theorem scanS (t : PR 2) (i x : M) : at2 (scan t) (S i) x =
    cond (at2 (scan t) i x) (eqv (at2 t i x) O Z (S i)) (at2 (scan t) i x) := by
  unfold at2 scan
  rw [Equations.recS,chooseE,eqvE,twoE,constE,Equations.zero,incE,
    Equations.proj,Equations.proj,Equations.proj];rfl

theorem scanBad {t : PR 2} (h : at2 (scan t) n x ≠ Z) :
    P (at2 (scan t) n x) <ₚ n ∧ at2 t (P (at2 (scan t) n x)) x ≠ O := by
  refine Model.induction (fun i => at2 (scan t) i x ≠ Z →
    P (at2 (scan t) i x) <ₚ i ∧ at2 t (P (at2 (scan t) i x)) x ≠ O)
    (by pra_matrix) ?_ ?_ n h
  · rw [scanZ]; intro e; exact False.elim (e rfl)
  · intro i ih
    rw [scanS]
    by_cases e : at2 (scan t) i x = Z
    · rw [e,condZ]
      by_cases a : at2 t i x = O
      · rw [eqvHit _ _ a];intro b;exact False.elim (b rfl)
      · rw [eqvMiss _ _ a,predS];exact fun _ => ⟨leR _,a⟩
    · rw [condNZ e]
      exact fun _ => ⟨leTrans (ih e).1 (leStep _),(ih e).2⟩

theorem scanPersist {t : PR 2} (h : at2 (scan t) i x ≠ Z) (e : i ≤ₚ n) :
    at2 (scan t) n x = at2 (scan t) i x := by
  have k : ∀ j, at2 (scan t) (i ⊕ₚ j) x = at2 (scan t) i x := by
    refine Model.induction _ (by pra_matrix) ?_ ?_
    · rw [addZ]
    · intro j ih;rw [addS,scanS,ih,condNZ h]
  have g := k (n ⊖ₚ i)
  rw [invSub _ _ e] at g
  exact g

theorem scanIff {t : PR 2} :
    at2 (scan t) n x = Z ↔ ∀ i, i <ₚ n → at2 t i x = O := by
  constructor
  · intro e i hi
    have u : at2 (scan t) (S i) x = Z := by
      by_cases h : at2 (scan t) (S i) x = Z
      · exact h
      · exact (scanPersist h hi).symm.trans e
    have v : at2 (scan t) i x = Z := by
      by_cases h : at2 (scan t) i x = Z
      · exact h
      · exact (scanPersist h (leTrans (leStep _) hi)).symm.trans e
    rw [scanS,v,condZ] at u
    by_cases a : at2 t i x = O
    · exact a
    · rw [eqvMiss _ _ a] at u;exact False.elim (Equations.nz _ u)
  · intro h;apply Classical.byContradiction;intro d
    exact (scanBad d).2 (h _ (scanBad d).1)

theorem scanLeast {t : PR 2} (h : at2 (scan t) n x ≠ Z) :
    ∀ i, i <ₚ P (at2 (scan t) n x) → at2 t i x = O := by
  apply scanIff.mp
  apply Classical.byContradiction
  intro u
  have lt := (scanBad h).1
  have e := scanPersist u (leTrans (leStep _) lt)
  have v := (scanBad u).1
  rw [← e] at v
  exact notLT _ v

def every (t : PR 2) : PR 2 := Code.chooseZero
  (Code.two (scan t) (.proj 0) (.proj 1)) (Code.constant 1) .zero

theorem everyIff {t : PR 2} : at2 (every t) n x = O ↔ ∀ i, i <ₚ n → at2 t i x = O := by
  rw [← scanIff]
  conv => lhs;lhs;unfold at2 every;rw [chooseE,twoE,Equations.proj,Equations.proj,
    constE,Equations.zero]
  change cond (at2 (scan t) n x) O Z = O ↔ _
  by_cases h : at2 (scan t) n x = Z
  · rw [h,condZ];exact iff_of_true rfl rfl
  · rw [condNZ h];exact iff_of_false (fun e => Equations.nz _ e.symm) h

#print axioms scanLeast
#print axioms everyIff
end Aperture.PRA.Rows
