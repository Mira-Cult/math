import PRALogic.ModelAutomation.PackedRows

/-! Bounded Boolean scans and strong induction derived using only quantifier-free PRA induction. -/
namespace Aperture.PRA.Packed.Rows
open Bridge
attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M] {x y i j n w : M}

def scan (t : PR 2) : PR 2 := .recN .zero
  (Code.chooseZero (.proj 0)
    (Code.eqIf (Code.two t (.proj 1) (.proj 2)) (Code.constant 1) .zero (Code.inc (.proj 1)))
    (.proj 0))

theorem scanZ (t : PR 2) (x : M) : at2 (scan t) Z x = Z := by
  unfold at2 scan
  rw [Equations.recZ,Equations.zero]

theorem scanS (t : PR 2) (i x : M) : at2 (scan t) (S i) x =
    cond (at2 (scan t) i x) (if at2 t i x=O then Z else S i) (at2 (scan t) i x) := by
  unfold at2 scan
  rw [Equations.recS,chooseE,eqIfE',twoE,constE,Equations.zero,incE,
    Equations.proj,Equations.proj]
  simp only [Equations.proj,push,Fin.cases_zero]
  rfl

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
      · simp only [a,eq_self,ite_true];intro b;exact False.elim (b rfl)
      · simp only [a,ite_false,predS];exact fun _ => ⟨leR _,a⟩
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
    · simp only [a,ite_false] at u;exact False.elim (Equations.nz _ u)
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

theorem strongBool (t : PR 2) (x : M)
    (h : ∀ n : M, (∀ i, i<ₚ n → at2 t i x=O) → at2 t n x=O) : ∀ n, at2 t n x=O := by
  have all : ∀ n, at2 (every t) n x=O := by
    refine Model.induction _ (by pra_matrix) ?_ ?_
    · exact everyIff.mpr (fun i hi => False.elim (noSuccZ _ hi))
    · intro i ih
      have hi := everyIff.mp ih
      exact everyIff.mpr (fun j hj => by
        rcases ltOrEq (lePred hj) with lt|e
        · exact hi j lt
        · subst j;exact h i hi)
  intro n
  exact (everyIff.mp (all (S n))) n (leR _)

theorem strongBool1 (t : PR 1)
    (h : ∀ n : M, (∀ i, i<ₚ n → at1 t i=O) → at1 t n=O) : ∀ n : M, at1 t n=O := by
  let t' : PR 2 := Code.one t (.proj 0)
  have hh (n : M) : at2 t' n Z=at1 t n := by unfold at2 t';rw [oneE,Equations.proj];rfl
  intro n
  rw [←hh]
  apply strongBool t' Z
  intro n ih
  rw [hh]
  exact h n (fun i hi => (hh i).symm ▸ ih i hi)

#print axioms strongBool1
#print axioms scanLeast
#print axioms everyIff
end Aperture.PRA.Packed.Rows

