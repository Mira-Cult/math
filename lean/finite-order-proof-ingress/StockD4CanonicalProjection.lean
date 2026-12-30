import StockD4FrameSelect
import StockSponsorPRACoding

/-! Selection of an out-of-range physical port yields exactly zero,
which cannot occur in a canonical signed target roof. Thus after
proving actual ordered projection onto an already accepted child,
no separate arithmetic bound for each selector is needed. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4CanonicalProjection
open Bridge Code StockSponsor.PRA
open StockD4FrameSort (frameOk checkSigned)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockD4FrameSelect (acceptance fits)
open StockSponsor.Number (selectRows)
open StockModelOrderedCat (size drop_app_prefix)
open StockPairRaw (cons_eta)
variable {M : Type} [Ops M] [Model M]

theorem tail_nil : at1 tailPR (Z : M) = Z := tailPR_Z

theorem app_right_nil (w : M) : StockRawAppend.app w Z = w := by
  have a (x : M) : at2 StockRawAppend.appPR x Z = StockRawAppend.app x Z :=
    StockRawAppend.app_exact x Z
  have b (x : M) : at2 (.proj 0) x (Z : M) = x := by
    unfold at2
    rw [Equations.proj]
    rfl
  refine (a w).symm.trans ?_
  refine Eq.trans ?_ (b w)
  apply strong_induction_eq
  intro n older
  rw [a,b]
  by_cases h : n = Z
  · rw [h,StockRawAppend.app_zero]
  · let c := head n
    let t := tail n
    have e : n = consN c t := (cons_eta n h).symm
    have bound : S t ≤ₚ n := by rw [e]; exact consGrows _ _
    have it := older t bound
    rw [a,b] at it
    rw [e,StockRawAppend.app_cons,it]

theorem lookup_oob (i w : M) (bound : size w ≤ₚ i) : valAtM i w = Z := by
  have atEnd := drop_app_prefix w (Z : M)
  rw [app_right_nil] at atEnd
  have step : run tailPR (size w ⊕ₚ (i ⊖ₚ size w)) w = run tailPR (i ⊖ₚ size w) Z := by
    rw [runPlus,atEnd]
  rw [invSub _ _ bound,Aperture.PRA.pad (runZ tailPR (Z : M)) tail_nil (leZ _)] at step
  change head (run tailPR i w) = Z
  rw [step,StockPairRaw.head_zero]

theorem zero_reject : at1 checkSigned (Z : M) = Z := by
  let v := push (Z : M) Fin.elim0
  have v0 : v 0 = Z := rfl
  change eval checkSigned v = _
  unfold checkSigned
  rw [pMatchIte,Equations.proj,v0,
    fieldM_Z 0,ite_eq_right (Ne.symm (lit_ne_zero 16 : (lit 17 : M) ≠ Z)),
    pMatchIte,Equations.proj,v0,fieldM_Z 0,
    ite_eq_right (Ne.symm (lit_ne_zero 17 : (lit 18 : M) ≠ Z)),Equations.zero]

def safeIf : PR 2 := chooseZero (one frameOk (selectRows (.proj 0) (.proj 1)))
  (inc .zero) acceptance

theorem safeIf_eval (is F : M) :
    at2 safeIf is F = O ↔
      (at1 frameOk (selectRowsM is F) = O → at2 acceptance is F = O) := by
  let v := push is (push F Fin.elim0)
  have v0 : v 0 = is := rfl
  have v1 : v 1 = F := rfl
  change eval safeIf v = O ↔ _
  unfold safeIf
  rw [chooseE,oneE,selectRowsE,Equations.proj,Equations.proj,v0,v1]
  rcases StockD4FrameStructure.flag (selectRowsM is F) with h|h
  · rw [h,condZ,incE,Equations.zero]
    exact ⟨fun _ nz => False.elim (zeroNeOne nz),fun _ => rfl⟩
  · rw [h,condNZ oneNeZero]
    exact ⟨fun eq _ => eq,fun eq => eq rfl⟩

theorem safe (is F : M) (well : at1 frameOk (selectRowsM is F) = O) :
    ∀ j : M, j <ₚ at1 lenPR is → valAtM j is <ₚ at1 lenPR F := by
  have one (k : M) : at2 (inc .zero) k F = O := by
    unfold at2
    rw [incE,Equations.zero] <;> rfl
  have done : at2 safeIf is F = at2 (inc .zero) is F := by
    apply strong_induction_eq
    intro k ih
    rw [one]
    apply (safeIf_eval k F).mpr
    intro good
    apply (fits k F).mpr
    by_cases zero : k = Z
    · intro j low
      rw [zero,lenPR_Z] at low
      exact False.elim (noSuccZ _ low)
    · let a := head k
      let t := tail k
      have eq : k = consN a t := (cons_eta k zero).symm
      have low : S t ≤ₚ k := by rw [eq]; exact consGrows _ _
      have prev := ih t low
      rw [one] at prev
      rw [eq,selectRowsM_cons,StockD4FrameStructure.cons] at good
      have tailGood := (fits t F).mp ((safeIf_eval t F).mp prev good.2)
      have firstGood : a <ₚ at1 lenPR F := by
        rcases leOrLt (at1 lenPR F) a with excess | h
        · have fault := good.1
          rw [lookup_oob a F excess,zero_reject] at fault
          exact False.elim (zeroNeOne fault)
        · exact h
      intro j cap
      rw [eq,lenPR_cons] at cap
      rw [eq]
      by_cases zeroJ : j = Z
      · rw [zeroJ,valAtM_cons_Z]
        exact firstGood
      · rw [← pos zeroJ,valAtM_cons_S]
        exact tailGood (P j) (lePred (show S (S (P j)) ≤ₚ S (at1 lenPR t) from
          (pos zeroJ).symm ▸ cap))
  rw [one] at done
  exact (fits is F).mp ((safeIf_eval is F).mp done well)

#print axioms lookup_oob
#print axioms safe
end Aperture.PRA.StockD4CanonicalProjection
