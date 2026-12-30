import StockSponsorPRADelayedNominal

/-!
**Search terms** · fresh nominal | boundPR | signed bracket | arbitrary-model roof equality
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockD4CodeHeader (instr_mk frame_mk plan_mk)
open StockD4CompanionInvariant (wanted previous)
open StockD4LeafInfer (tagWord firstArg)
open StockSponsor.Static.Occurrence (target inferAt)

open StockIndexedUnifiedPRRawPaintRows (boundPR boundStep mapVec)
open StockIndexedUnifiedPRTable (tablePR)
open StockIndexedUnifiedPRPaintThin (node2 vector2)
open Static (Rep)
open RichGentzen (Br)

theorem bound_zero : at1 boundPR (Z : M) = Z := by
  rw [boundPR,appendPR_eq]
  let tb : M := at1 (tablePR boundStep) Z
  change at2 boundStep Z tb = Z
  unfold at2 boundStep
  have hp : push (Z : M) (push tb Fin.elim0) 0 = Z := rfl
  rw [chooseE,Equations.proj,hp,condZ,Equations.zero]

theorem bound_cons (a b : M) : at1 boundPR (consN a b) =
    maxM (roofM (fieldM (fieldM a 2) 1)) (at1 boundPR b) := by
  rw [boundPR,appendPR_eq]
  let tb := at1 (tablePR boundStep) (consN a b)
  change at2 boundStep (consN a b) tb = _
  unfold at2 boundStep
  have hp : push (consN a b) (push tb Fin.elim0) 0 = consN a b := rfl
  have hq : push (consN a b) (push tb Fin.elim0) 1 = tb := rfl
  have nz : consN a b ≠ Z := Equations.nz _
  rw [chooseE,Equations.proj,hp,condNZ nz,bigE,oneE,fieldE,fieldE,oneE,oneE,
    Equations.proj,hp,predE,fE,priorE,oneE,oneE,Equations.proj,Equations.proj,hp,hq,predE,gE]
  have l : Aperture.PRA.F (Aperture.PRA.P (consN a b)) = a := by rw [consN,predS,fstPair]
  have r : G (Aperture.PRA.P (consN a b)) = b := by rw [consN,predS,sndPair]
  rw [l,r]
  exact congrArg (maxM _) (priorM_tableM boundStep (show b <ₚ consN a b from consGrows _ _))

def asRow : PR 2 := node2 19 (node2 16 .zero .zero) (.proj 0)

theorem asRow_eval (a : M) : fieldM (at2 asRow a Z) 2 = a := by
  unfold at2 asRow node2 vector2
  simp only [pushE,StockWordFields.const_model,Equations.zero,Equations.proj]
  exact fieldM_node2_2 19 (node2M 16 Z Z) a

theorem rowBound (D : M) : at1 boundPR (at2 (mapVec asRow) D Z) = brRoofM D := by
  let f : PR 2 := one boundPR (two (mapVec asRow) (.proj 0) .zero)
  let g : PR 2 := one brRoofPR (.proj 0)
  have fe (w : M) : at2 f w Z = at1 boundPR (at2 (mapVec asRow) w Z) := by
    unfold at2 f; rw [oneE,twoE,Equations.proj,Equations.zero]; rfl
  have ge (w : M) : at2 g w Z = brRoofM w := by
    unfold at2 g; rw [oneE,Equations.proj]; rfl
  rw [← fe,← ge]
  apply strong_induction_eq
  intro w ih
  rw [fe,ge]
  by_cases e : w = Z
  · rw [e,mapVec_Z,bound_zero,brRoofM_Z]
  · have h := cons_eta w e
    have lt : tail w <ₚ w := by
      conv => rhs; rw [← h]
      exact consGrows _ _
    have rec' := ih _ lt
    rw [fe,ge] at rec'
    rw [← h,mapVec_cons,bound_cons,asRow_eval,rec',brRoofM_cons]

theorem rep_bound {X : Type} {u : X → Nat} {l : X → Br} (p : Rep u l) (x : M) :
    at1 p.RichGentzen_bound.out.pr x = brRoofM (at1 p.out.pr x) := by
  unfold Rep.RichGentzen_bound Static.fromCalc
  rw [Calc_map_M,Calc_combine_M,Calc_K_M]
  exact rowBound _

#print axioms rowBound
#print axioms rep_bound
end StockSponsor.PRA.Delayed
