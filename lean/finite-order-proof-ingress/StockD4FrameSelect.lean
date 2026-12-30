import StockD4FrameStructure
import StockD4CodeThin

/-! Actual ordered Thin projection preserves the canonical target frame in
every PRA model. The induction matrix checks encoded selectors, not
meta-level universal quantification over an arbitrary model set. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4FrameSelect
open Bridge Code StockSponsor.PRA
open StockD4FrameSort (frameOk checkSigned safe)
open StockD4CodeThin (routeCheck route_eval)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockSponsor.Number (selectRows)
open StockPairRaw (cons_eta)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def acceptance : PR 2 := routeCheck (.proj 0) (.proj 1)
def impliesCheck : PR 2 := chooseZero acceptance (inc .zero)
  (one frameOk (selectRows (.proj 0) (.proj 1)))

theorem fits (is F : M) :
    at2 acceptance is F = O ↔ ∀ j : M, j <ₚ at1 lenPR is → valAtM j is <ₚ at1 lenPR F := by
  let v := push is (push F Fin.elim0)
  have v0 : v 0 = is := rfl
  have v1 : v 1 = F := rfl
  change eval acceptance v = O ↔ _
  unfold acceptance
  rw [route_eval,Equations.proj,Equations.proj,v0,v1]

theorem flag (is F : M) : at2 acceptance is F = Z ∨ at2 acceptance is F = O := by
  change eval acceptance (push is (push F Fin.elim0)) = Z ∨
    eval acceptance (push is (push F Fin.elim0)) = O
  unfold acceptance routeCheck
  rw [pEqE]
  split
  · exact .inr rfl
  · exact .inl rfl

theorem local_iff (is F : M) :
    at2 impliesCheck is F = O ↔
     (at2 acceptance is F = O → at1 frameOk (selectRowsM is F) = O) := by
  let v := push is (push F Fin.elim0)
  have v0 : v 0 = is := rfl
  have v1 : v 1 = F := rfl
  change eval impliesCheck v = O ↔ eval acceptance v = O → _
  unfold impliesCheck
  rw [chooseE]
  rcases flag is F with x|x
  · change eval acceptance v = Z at x
    rw [x,condZ,incE,Equations.zero]
    exact ⟨fun _ h => False.elim (zeroNeOne h),fun _ => rfl⟩
  · change eval acceptance v = O at x
    rw [x,condNZ oneNeZero,oneE,selectRowsE,Equations.proj,Equations.proj,v0,v1]
    exact ⟨fun t _ => t,fun t => t rfl⟩

theorem projected (is F : M) (r : at1 frameOk F = O)
    (hf : ∀ j : M, j <ₚ at1 lenPR is → valAtM j is <ₚ at1 lenPR F) :
    at1 frameOk (selectRowsM is F) = O := by
  have out (k : M) : at2 (inc (.zero : PR 2)) k F = O := by
    unfold at2
    rw [incE,Equations.zero]
    rfl
  have baseline : at2 impliesCheck is F = at2 (inc .zero) is F := by
    apply strong_induction_eq
    intro k ih
    rw [out,local_iff,fits]
    intro h
    by_cases z : k = Z
    · rw [z,selectRowsM_Z]
      exact StockD4FrameStructure.nil
    · let a := head k
      let t := tail k
      have kg : k = consN a t := (cons_eta k z).symm
      have kl : S t ≤ₚ k := by rw [kg]; exact consGrows _ _
      have ht := ih t kl
      rw [out,local_iff] at ht
      rw [kg,selectRowsM_cons,StockD4FrameStructure.cons]
      have len : at1 lenPR k = S (at1 lenPR t) := by rw [kg,lenPR_cons]
      have low : a <ₚ at1 lenPR F := by
        have v := h Z (by rw [len]; exact leSucc (leZ _))
        rw [kg,valAtM_cons_Z] at v
        exact v
      refine ⟨(safe F).mp r a low,ht ((fits t F).mpr ?_)⟩
      intro j jlt
      have v := h (S j) (by rw [len]; exact leSucc jlt)
      rw [kg,valAtM_cons_S] at v
      exact v
  rw [out,local_iff] at baseline
  exact baseline ((fits is F).mpr hf)

#print axioms projected
end Aperture.PRA.StockD4FrameSelect
