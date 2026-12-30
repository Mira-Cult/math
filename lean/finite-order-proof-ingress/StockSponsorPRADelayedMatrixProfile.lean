import StockSponsorPRADelayedMatrixScopes
/-!
**Search terms** · EqSubst | QF invariant | formula demand | de Bruijn depth | formPR
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Covariance
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable

def coord (f m : M) := at2 formPR f m
def tmcoord (a m : M) := at2 (termPR (.proj 0) (.proj 1)) a m

theorem tmval {n : Nat} (x y : PR n) (g : Fin n → M) :
    eval (termPR x y) g = tmcoord (eval x g) (eval y g) := by
  unfold tmcoord at2 termPR
  simp only [equalEval,level_eval,incE,Equations.zero,testTag,source_tag,source_field,
    oneE,Equations.proj,const_model]
  rfl

noncomputable def way (s l r a b m : M) :=
  cond m (if Numeric.level a = l then if Numeric.level b = r then O else Z else Z)
    (if m = O then maxM (S s) (maxM (tmcoord a m) (tmcoord b m))
    else maxM (tmcoord a m) (tmcoord b m))

noncomputable def gate (s v m : M) := cond m v
  (if m = O then maxM (S s) v else if m = S (S s) then Aperture.PRA.P v else v)

def join (a b m : M) := cond m (cond a Z b) (maxM a b)

theorem coord_rec (f m : M) (nz : f ≠ Z) :
    let k := fieldM f 0
    let a := fieldM f 1
    let b := fieldM f 2
    let c := fieldM f 3
    let l := coord a m
    let r := coord b m
    coord f m =
      if k = lit 0 then cond m O Z else
      if k = lit 1 then way a a a b c m else
      if k = lit 2 then way (S a) a (S a) b c m else
      if k = lit 3 then l else
      if k = lit 4 then join l r m else
      if k = lit 5 then join l r m else
      if k = lit 6 then join l r m else gate a r m := by
  intro k a b c l r
  unfold coord formPR
  rw [appendAt_eq]
  let g := push f (push (at2 (tableAt formStep) f m) (push m Fin.elim0))
  have g0 : g 0 = f := rfl
  have g1 : g 1 = at2 (tableAt formStep) f m := rfl
  have g2 : g 2 = m := rfl
  change eval formStep g = _
  simp only [formStep,testTag,compareCoord,equalEval,tmval,level_eval,source_tag,
    source_field,priorE,bigE,incE,Equations.proj,Equations.zero,g0,g1,g2,
    const_model,chooseE,oneE,predE]
  rw [priorM_tableAtM _ _ (fieldM_lt_any nz 1),priorM_tableAtM _ _ (fieldM_lt_any nz 2)]
  rfl

def tagged (f : M) := coord f Z ≠ Z
def width (f : M) := coord f O
def need (f s : M) := coord f (S (S s))

theorem depth_next (n f c : M) :
    at3 depthTest (S n) f c = O ↔
      at3 depthTest n f c = O ∧ need f n ≤ₚ valAtM n c := by
  have h : at3 depthTest (S n) f c = cond (need f n ⊖ₚ valAtM n c)
      (at3 depthTest n f c) Z := by
    unfold at3 depthTest
    rw [Equations.recS,depthTestStep,valAtM_eq_lookup]
    simp only [chooseE,subE,twoE,incE,valuePRE,Equations.proj,Equations.zero]
    rfl
  rw [h]
  unfold LEq
  by_cases e : need f n ⊖ₚ valAtM n c = Z
  · rw [e,condZ]; simp
  rw [condNZ e]
  simp only [e,and_false,Ne.symm oneNeZero]

theorem formed (f c : M) (h : at2 wfPR f c = O) :
    tagged f ∧ width f ≤ₚ size c ∧ ∀ i, i <ₚ width f → need f i ≤ₚ valAtM i c := by
  have eq : at2 wfPR f c =
      cond (coord f Z) Z (cond (width f ⊖ₚ size c) (at3 depthTest (size c) f c) Z) := by
    unfold at2 wfPR
    simp only [chooseE,twoE,Equations.proj,Equations.zero,subE,incE,oneE,threeE]
    rfl
  rw [eq] at h
  by_cases e : coord f Z = Z
  · rw [e,condZ] at h
    exact False.elim (oneNeZero h.symm)
  rw [condNZ e] at h
  by_cases w : width f ⊖ₚ size c = Z
  · rw [w,condZ] at h
    refine ⟨e,w,fun i hi => ?_⟩
    refine (initialSegment (fun j => need f j ≤ₚ valAtM j c)
      (fun j => at3 depthTest j f c = O) (by pra_matrix) ?_
      (fun j => depth_next j f c) _).mp h i (leTrans hi w)
    unfold at3 depthTest
    rw [Equations.recZ,incE,Equations.zero]; rfl
  rw [condNZ w] at h
  exact False.elim (oneNeZero h.symm)

#print axioms coord_rec
#print axioms formed
end StockSponsor.PRA.Delayed.Covariance
