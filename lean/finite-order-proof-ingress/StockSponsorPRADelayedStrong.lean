import StockSponsorPRABillLaws
import StockLegacyInitGate

/-!
**Search terms** · quantifier-free strong induction | course of values | packed parameters
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.PRA
open Aperture.Code (one two first second eqIf inc chooseZero)
variable {M : Type} [Ops M] [Model M]

private def side (q : PR 2) (s : PR 1) : PR 2 :=
  two q (.proj 0) (one s (.proj 1))

private theorem left_eval (q : PR 2) (x a b : M) :
    at2 (side q Aperture.Code.first) x (pairN a b) = at2 q x a := by
  unfold side at2
  rw [twoE,oneE,Equations.proj,Equations.proj,fE]
  exact congrArg (at2 q x) (fstPair _ _)

private theorem right_eval (q : PR 2) (x a b : M) :
    at2 (side q second) x (pairN a b) = at2 q x b := by
  unfold side at2
  rw [twoE,oneE,Equations.proj,Equations.proj,gE]
  exact congrArg (at2 q x) (sndPair _ _)

private theorem collect {n : Nat} (a : M → Fin n → M)
    (h : ∀ i, ∃ q : PR 2, ∃ e : M, ∀ x, at2 q x e = a x i) :
    ∃ g : Fin n → PR 2, ∃ e : M, ∀ x i, at2 (g i) x e = a x i := by
  induction n with
  | zero => exact ⟨Fin.elim0,Z,fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨q,u,hq⟩ := h 0
    obtain ⟨g,v,hg⟩ := ih (fun x i => a x i.succ) (fun i => h i.succ)
    refine ⟨Fin.cases (side q Aperture.Code.first) (fun i => side (g i) second),pairN u v,?_⟩
    intro x i
    cases i using Fin.cases with
    | zero => exact (left_eval q x u v).trans (hq x)
    | succ j => exact (right_eval (g j) x u v).trans (hg x j)

theorem packTerm {a : M → M} (h : Term a) :
    ∃ q : PR 2, ∃ e : M, ∀ x, at2 q x e = a x := by
  induction h with
  | arg => exact ⟨.proj 0,Z,fun x => Equations.proj _ _⟩
  | par v => exact ⟨.proj 1,v,fun x => Equations.proj _ _⟩
  | @call n f a _ ih =>
    obtain ⟨g,e,hg⟩ := collect a ih
    refine ⟨.comp f g,e,fun x => ?_⟩
    unfold at2
    rw [Equations.comp]
    exact congrArg (eval f) (funext (hg x))

theorem packQF {p : M → Prop} (h : QF p) :
    ∃ q : PR 2, ∃ e : M, ∀ x, at2 q x e = Z ↔ p x := by
  induction h with
  | bot =>
    refine ⟨inc .zero,Z,fun x => ?_⟩
    unfold at2
    rw [incE,Equations.zero]
    exact iff_false_intro (Equations.nz _)
  | eq ha hb =>
    obtain ⟨a,u,hu⟩ := packTerm ha
    obtain ⟨b,v,hv⟩ := packTerm hb
    refine ⟨eqIf (side a Aperture.Code.first) (side b second) .zero (inc .zero),pairN u v,fun x => ?_⟩
    unfold at2
    rw [StockLegacyInitGate.equalEval,incE,Equations.zero]
    rw [← at2,← at2,left_eval,right_eval,hu,hv]
    split <;> rename_i e <;> simp [e,Equations.nz]
  | imp _ _ ih ik =>
    obtain ⟨a,u,hu⟩ := ih
    obtain ⟨b,v,hv⟩ := ik
    refine ⟨chooseZero (side a Aperture.Code.first) (side b second) .zero,pairN u v,fun x => ?_⟩
    unfold at2
    rw [chooseE,Equations.zero,← at2,← at2,left_eval,right_eval]
    simp only [← hu,← hv]
    by_cases e : at2 a x u = Z
    · rw [e,condZ]; simp
    · rw [condNZ e]; simp [e]
  | conj _ _ ih ik =>
    obtain ⟨a,u,hu⟩ := ih
    obtain ⟨b,v,hv⟩ := ik
    refine ⟨chooseZero (side a Aperture.Code.first) (side b second) (inc .zero),pairN u v,fun x => ?_⟩
    unfold at2
    rw [chooseE,incE,Equations.zero,← at2,← at2,left_eval,right_eval]
    simp only [← hu,← hv]
    by_cases e : at2 a x u = Z
    · rw [e,condZ]; simp
    · rw [condNZ e]; simp [e,Equations.nz]
  | disj _ _ ih ik =>
    obtain ⟨a,u,hu⟩ := ih
    obtain ⟨b,v,hv⟩ := ik
    refine ⟨chooseZero (side a Aperture.Code.first) .zero (side b second),pairN u v,fun x => ?_⟩
    unfold at2
    rw [chooseE,Equations.zero,← at2,← at2,left_eval,right_eval]
    simp only [← hu,← hv]
    by_cases e : at2 a x u = Z
    · rw [e,condZ]; simp
    · rw [condNZ e]; simp [e]

theorem strongQF (p : M → Prop) (qf : QF p)
    (step : ∀ x, (∀ y, y <ₚ x → p y) → p x) : ∀ x, p x := by
  obtain ⟨q,e,h⟩ := packQF qf
  intro x
  apply (h x).mp
  apply strong_induction
  exact fun z ih => (h z).mpr (step z (fun y lt => (h y).mp (ih y lt)))

#print axioms strongQF
end StockSponsor.PRA.Delayed
