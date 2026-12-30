import OriginalSeedRecoder.Arithmetic.PRALoop

/-! Find the first zero of a PR predicate up to a model-valued bound.
The induction predicates are quantifier-free PR equations, not the
displayed universal characterization of the returned least index. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelFirstZero
open Bridge Code
variable {M : Type} [Ops M] [Model M]

def next (flag : PR 2) : PR 3 :=
  let old := PR.proj 0
  let i := PR.proj 1
  chooseZero old (chooseZero (two flag i (.proj 2)) (inc i) .zero) old

def seekPR (flag : PR 2) : PR 2 := .recN .zero (next flag)
def find (flag : PR 2) (s i : M) := at2 (seekPR flag) i s

theorem zero (flag : PR 2) (s : M) : find flag s Z = Z := by
  unfold find at2 seekPR
  rw [Equations.recZ,Equations.zero]

theorem succ (flag : PR 2) (s i : M) :
    find flag s (S i) = cond (find flag s i)
      (cond (at2 flag i s) (S i) Z) (find flag s i) := by
  unfold find at2 seekPR
  rw [Equations.recS]
  unfold next
  simp only [chooseE,twoE,incE,Equations.proj,Equations.zero]
  rfl

theorem store (f : PR 2) (s i : M) (h : find f s i ≠ Z) (d : M) :
    find f s (i ⊕ₚ d) = find f s i := by
  refine Model.induction (fun u => find f s (i ⊕ₚ u) = find f s i) ?_ ?_ ?_ d
  · unfold find
    pra_matrix
  · rw [addZ]
  · intro u ih
    rw [addS,succ,ih,condNZ h]

theorem at_hit (f : PR 2) (s i : M) (test : at2 f i s = Z) : find f s (S i) ≠ Z := by
  rw [succ,test,condZ]
  by_cases old : find f s i = Z
  · rw [old,condZ]
    exact Equations.nz _
  · rw [condNZ old]
    exact old

theorem selected (f : PR 2) (s i : M) :
    let ticket := find f s i
    ticket = Z ∨
      (ticket ≠ Z ∧ S (P ticket) ≤ₚ i ∧ at2 f (P ticket) s = Z ∧ find f s (P ticket) = Z) := by
  refine Model.induction (fun n =>
    find f s n = Z ∨ (find f s n ≠ Z ∧ S (P (find f s n)) ≤ₚ n ∧ at2 f (P (find f s n)) s = Z ∧
      find f s (P (find f s n)) = Z)) ?_ ?_ ?_ i
  · unfold find LEq
    pra_matrix
  · exact .inl (zero f s)
  · intro n h
    rcases h with z|⟨nz,room,field,earlier⟩
    · rw [succ,z,condZ]
      by_cases is : at2 f n s = Z
      · rw [is,condZ,predS]
        exact .inr ⟨Equations.nz _,leR _,is,z⟩
      · rw [condNZ is]
        exact .inl rfl
    · rw [succ,condNZ nz]
      exact .inr ⟨nz,leTrans room (leStep _),field,earlier⟩

theorem first (f : PR 2) (s bound : M) (hit : at2 f bound s = Z) :
    let m := P (find f s (S bound))
    m ≤ₚ bound ∧ at2 f m s = Z ∧ (∀ j : M, S j ≤ₚ m → at2 f j s ≠ Z) := by
  let m := P (find f s (S bound))
  have nz := at_hit f s bound hit
  obtain ⟨_,le,there,before⟩ := (selected f s (S bound)).resolve_left nz
  change m ≤ₚ bound ∧ at2 f m s = Z ∧ _
  refine ⟨lePred le,there,fun j low zeroAt => ?_⟩
  have got := at_hit f s j zeroAt
  have kept := store f s (S j) got (m ⊖ₚ S j)
  rw [invSub _ _ low] at kept
  exact got (kept.symm.trans before)

#print axioms first
end Aperture.PRA.StockModelFirstZero
