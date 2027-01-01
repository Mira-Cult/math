import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemSyntax
import ParameterFreeReadersCoding.EnvEvalOracleScope
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID
theorem Formula.replaceLowerSucc (A W : Formula) (i : Nat)
    (hA : A.lower (i+1)) (hW : W.lower i) : (A.replace i W).lower i := by
  induction A generalizing W with
  | arith => trivial
  | row j t b =>
    by_cases he : j=i
    · have ht : (W.at t).lower i := (W.lower_subst i _).2 hW
      cases b <;> simpa [Formula.replace,he,Formula.lower_neg] using ht
    · simp only [Formula.lower] at hA
      simpa [Formula.replace,he,Formula.lower] using (show j<i by omega)
  | conj a b ia ib | disj a b ia ib =>
    exact ⟨ia W hA.1 hW,ib W hA.2 hW⟩
  | all a ia | ex a ia =>
    exact ia _ hA ((W.lower_rename i _).2 hW)

namespace OpenProgress.Skolem
open PRSource
open ND
theorem validWordLower (i : Nat) (p : Prenex.Form)
    (h : p.matrix.lower (i+1)) : (validWord i p).lower i := by
  unfold validWord
  simp only [Formula.lower, Formula.lower_neg, graphAtom, graphBody, true_and]
  apply Formula.replaceLowerSucc
  · exact (envEvalLower _ _ _).2 h
  · trivial

theorem nodeValidLower (i : Nat) (p : Prenex.Form)
    (h : p.matrix.lower (i+1)) : (nodeValid i p).lower i := by
  exact ⟨True.intro,(envEvalLower _ _ _).2 (validWordLower i p h)⟩

theorem treeChildLower (i k : Nat) (p : Prenex.Form)
    (h : p.matrix.lower (i+1)) : (treeChild i k p).lower i :=
  ⟨True.intro,((nodeValid i p).lower_subst i _).2 (nodeValidLower i p h),
    ((nodeValid i p).lower_subst i _).2 (nodeValidLower i p h)⟩

theorem nodeValidUnary (i : Nat) (p : Prenex.Form) : ∀ n∈(nodeValid i p).free,n=0 := by
  intro n hn
  have hh := mem_bindFree.mp hn
  rcases List.mem_append.mp hh with hg|he
  · simp [graphAtom,graphBody,Formula.free,NTerm.free,NTerm.rename] at hg
    omega
  · have hh := envEvalFree _ _ he
    simp [NTerm.free] at hh

theorem treeChildScope (i k : Nat) (p : Prenex.Form) : ∀ n∈(treeChild i k p).free,n<2 := by
  intro n hn
  rcases List.mem_append.mp hn with hg|h
  · simp [graphAtom,Formula.free,NTerm.free] at hg
    omega
  · rcases List.mem_append.mp h with hl|hr
    · obtain ⟨v,hv,hu⟩ := (nodeValid i p).free_subst (argSub (.var 0)) hl
      rw [nodeValidUnary i p v hv] at hu
      simp [argSub,NTerm.free] at hu
      omega
    · obtain ⟨v,hv,hu⟩ := (nodeValid i p).free_subst (argSub (.var 1)) hr
      rw [nodeValidUnary i p v hv] at hu
      simp [argSub,NTerm.free] at hu
      omega

theorem bankChildScope (i k : Nat) (tests : List Formula) : ∀ n∈(bankChild i tests k).free,n<2 := by
  induction tests generalizing k with
  | nil => simp [bankChild,Formula.free]
  | cons t ts ih =>
    intro n hn
    rcases List.mem_append.mp hn with h|h
    · exact treeChildScope i k _ n h
    · exact ih (k+1) n h

theorem operatorUnary (i : Nat) (tests : List Formula) : ∀ n∈(operator i i tests).free,n=0 := by
  intro n hn
  have hh := mem_bindFree.mp hn
  rcases List.mem_append.mp hh with h|h
  · have hl := bankChildScope i 1 tests (n+1) (by simpa only [Formula.free_neg] using h)
    omega
  · simp [Formula.free,NTerm.free] at h
theorem bankChildLower (i k : Nat) (tests : List Formula)
    (h : ∀ t∈tests,t.lower (i+1)) : (bankChild i tests k).lower i := by
  induction tests generalizing k with
  | nil => exact ⟨True.intro,True.intro⟩
  | cons t ts ih =>
    exact ⟨treeChildLower i k _ (Prenex.convertMatrixLower _ _ ((t.lower_neg _).2 (h t (by simp)))),
      ih (k+1) (fun a ha=>h a (List.mem_cons_of_mem _ ha))⟩

theorem operatorPositive (i : Nat) (tests : List Formula)
    (h : ∀ t∈tests,t.lower (i+1)) : (operator i i tests).pos i := by
  exact ⟨_root_.ParameterFreeReaders.Buchholz.ID.Formula.lower_pos _ _ ((Formula.lower_neg _ _).2 (bankChildLower i 1 tests h)),Or.inr ⟨rfl,rfl⟩⟩

#print axioms operatorPositive
#print axioms operatorUnary
end OpenProgress.Skolem
end ParameterFreeReaders.Buchholz.ID
