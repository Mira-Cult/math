import OrdinalAnalysisAdaptersPAModel436.PACheckerModel
import PRALogic.ModelAutomation.PackedInduction

/-! Every parameterized model-QF predicate has a PR Boolean test with a
single packed parameter. Thus ordinary model PRA induction gives strong
induction for those predicates, without admitting arbitrary external
predicates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace Aperture.PRA.Packed
open Aperture.Bridge Aperture.Code
open Aperture.PRA.Packed.Rows
open PALogic.Spec.PA.Certificate.NumericalCheck.Model (word wordGet)
attribute [local instance] Classical.propDecidable
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

/-- PR evaluation with one varying input and a single packed parameter. -/
theorem termReify {f : M→M} (h : Term f) :
    ∃ p : PR 2, ∃ a : M, ∀ x, at2 p x a = f x := by
  induction h with
  | arg => exact ⟨.proj 0,Z,fun x=>Equations.proj _ _⟩
  | par a => exact ⟨.proj 1,a,fun x=>Equations.proj _ _⟩
  | @call m p a hs ih =>
    classical
    let r (i : Fin m) : PR 2 := Classical.choose (ih i)
    let par (i : Fin m) : M := Classical.choose (Classical.choose_spec (ih i))
    have eq (i : Fin m) (x : M) : at2 (r i) x (par i) = a x i :=
      Classical.choose_spec (Classical.choose_spec (ih i)) x
    let w := word (List.ofFn par)
    let get (i : Fin m) : PR 2 := two wordGetDPR (constant i.val) (.proj 1)
    let f (i : Fin m) : PR 2 := two (r i) (.proj 0) (get i)
    refine ⟨.comp p f,w,fun x=>?_⟩
    unfold at2
    rw [Equations.comp]
    congr 1
    funext i
    rw [show f i=two (r i) (.proj 0) (get i) from rfl,twoE,Equations.proj]
    have hg : Aperture.PRA.eval (get i) (push x (push w Fin.elim0)) = par i := by
      rw [show get i = two wordGetDPR (constant i.val) (.proj 1) from rfl,twoE,constE,Equations.proj]
      change at2 wordGetDPR (lit i.val) w = par i
      rw [show w = word (List.ofFn par) from rfl,wordGet,List.getElem?_ofFn]
      simp [i.isLt]
    rw [hg]
    exact eq i x

private def leftPar (p : PR 2) : PR 2 := two p (.proj 0) (one first (.proj 1))
private def rightPar (p : PR 2) : PR 2 := two p (.proj 0) (one second (.proj 1))
private theorem leftParEval (p : PR 2) (x a b : M) : at2 (leftPar p) x (pairN a b)=at2 p x a := by
  unfold at2 leftPar
  rw [twoE,Equations.proj,oneE,Equations.proj,fE]
  change at2 p x (F (pairN a b)) = at2 p x a
  rw [fstPair]
private theorem rightParEval (p : PR 2) (x a b : M) : at2 (rightPar p) x (pairN a b)=at2 p x b := by
  unfold at2 rightPar
  rw [twoE,Equations.proj,oneE,Equations.proj,gE]
  change at2 p x (G (pairN a b)) = at2 p x b
  rw [sndPair]

theorem qfReify {f : M→Prop} (h : QF f) :
    ∃ p : PR 2, ∃ a : M, ∀ x, at2 p x a = if f x then O else Z := by
  induction h with
  | bot => exact ⟨.zero,Z,fun x=>by rw [ite_eq_right (fun h : False=>h)]; exact Equations.zero _⟩
  | eq hl hr =>
    obtain ⟨l,a,ha⟩ := termReify hl
    obtain ⟨r,b,hb⟩ := termReify hr
    refine ⟨eqIf (leftPar l) (rightPar r) (constant 1) .zero,pairN a b,fun x=>?_⟩
    unfold at2
    rw [eqIfE',constE,Equations.zero]
    change (if at2 (leftPar l) x (pairN a b)=at2 (rightPar r) x (pairN a b) then O else Z)=_
    rw [leftParEval,rightParEval,ha,hb]
  | @imp p q hp hq ih jh =>
    obtain ⟨l,a,ha⟩ := ih
    obtain ⟨r,b,hb⟩ := jh
    refine ⟨chooseZero (leftPar l) (constant 1) (rightPar r),pairN a b,fun x=>?_⟩
    unfold at2
    rw [chooseE,constE]
    change cond (at2 (leftPar l) x (pairN a b)) O (at2 (rightPar r) x (pairN a b))=_
    rw [leftParEval,rightParEval,ha,hb]
    by_cases h : p x
    · rw [ite_eq_left h,condNZ (show O≠(Z:M) from Equations.nz _)]
      simp [h]
    · rw [ite_eq_right h,condZ]
      simp [h]
  | @conj p q hp hq ih jh =>
    obtain ⟨l,a,ha⟩ := ih
    obtain ⟨r,b,hb⟩ := jh
    refine ⟨chooseZero (leftPar l) .zero (rightPar r),pairN a b,fun x=>?_⟩
    unfold at2
    rw [chooseE,Equations.zero]
    change cond (at2 (leftPar l) x (pairN a b)) Z (at2 (rightPar r) x (pairN a b))=_
    rw [leftParEval,rightParEval,ha,hb]
    by_cases h : p x
    · rw [ite_eq_left h,condNZ (show O≠(Z:M) from Equations.nz _)]
      simp [h]
    · rw [ite_eq_right h,condZ]
      simp [h]
  | @disj p q hp hq ih jh =>
    obtain ⟨l,a,ha⟩ := ih
    obtain ⟨r,b,hb⟩ := jh
    refine ⟨chooseZero (leftPar l) (rightPar r) (constant 1),pairN a b,fun x=>?_⟩
    unfold at2
    rw [chooseE,constE]
    change cond (at2 (leftPar l) x (pairN a b)) (at2 (rightPar r) x (pairN a b)) O=_
    rw [leftParEval,rightParEval,ha,hb]
    by_cases h : p x
    · rw [ite_eq_left h,condNZ (show O≠(Z:M) from Equations.nz _)]
      simp [h]
    · rw [ite_eq_right h,condZ]
      simp [h]

theorem strongQF (p : M→Prop) (qf : QF p)
    (step : ∀ n : M, (∀ i, i<ₚ n → p i) → p n) : ∀ n, p n := by
  obtain ⟨t,a,h⟩ := qfReify qf
  have h' (x : M) : at2 t x a = O ↔ p x := by
    rw [h]
    by_cases q : p x
    · simp [q]
    · rw [ite_eq_right q]
      simp [q,show (Z:M)≠O from Ne.symm (Equations.nz _)]
  intro n
  apply (h' n).mp
  apply strongBool t a
  intro i ih
  exact (h' i).mpr (step i (fun j hj => (h' j).mp (ih j hj)))

#print axioms termReify
#print axioms qfReify
#print axioms strongQF
end Aperture.PRA.Packed
