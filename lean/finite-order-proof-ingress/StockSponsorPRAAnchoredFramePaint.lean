import StockSponsorPRAAnchoredLine
import SourceProofTransport.Indexed.StockIndexedUnifiedPRRawPaintRows

/-! An arbitrary-model positional map for a given numerical scope word.
The scope is model data, not a natural constant smuggled into PR syntax. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Anchored
open Aperture.Bridge (PR)
open Aperture.Code (one two)
open Aperture.PRA
open Aperture.PRA.StockPairRaw (cons_eta tail_zero)
open Aperture.PRA.StockWordFields (push_model tail_model)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockIndexedUnifiedPRRawPaint (paintStep)
open StockIndexedUnifiedPRRawPaintRows (mapVec mapStep signPR)

attribute [local instance] Classical.propDecidable

variable {M : Type} [Ops M] [Model M]

def mapAtM (f : PR 2) (F rho : M) : M := at2 (mapVec f) F rho

theorem mapAt_unfold (f : PR 2) (w rho : M) :
    mapAtM f w rho =
      if w = Z then Z
      else consN (at2 f (Aperture.PRA.F (Aperture.PRA.P w)) rho)
        (valAtM (w ⊖ₚ S (G (Aperture.PRA.P w))) (at2 (tableAt (mapStep f)) w rho)) := by
  change at2 (appendAt (mapStep f)) w rho = _
  rw [appendAt_eq]
  let a := push w (push (at2 (tableAt (mapStep f)) w rho) (push rho Fin.elim0))
  change eval (mapStep f) a = _
  have a0 : eval (.proj 0 : PR 3) a = w := by rw [Equations.proj]; rfl
  have a1 : eval (.proj 1 : PR 3) a = at2 (tableAt (mapStep f)) w rho := by rw [Equations.proj]; rfl
  have a2 : eval (.proj 2 : PR 3) a = rho := by rw [Equations.proj]; rfl
  simp only [mapStep,chooseIte,push_model,twoE,oneE,predE,fE,gE,priorE,Equations.zero,a0,a1,a2] <;> rfl

theorem mapAt_Z (f : PR 2) (rho : M) : mapAtM f Z rho = Z := by
  rw [mapAt_unfold,ite_eq_left rfl]

theorem mapAt_cons (f : PR 2) (x xs rho : M) :
    mapAtM f (consN x xs) rho = consN (at2 f x rho) (mapAtM f xs rho) := by
  have h1 : Aperture.PRA.F (Aperture.PRA.P (consN x xs)) = x := by rw [consN,predS,fstPair]
  have h2 : G (Aperture.PRA.P (consN x xs)) = xs := by rw [consN,predS,sndPair]
  have nz : consN x xs ≠ Z := Equations.nz _
  rw [mapAt_unfold,ite_eq_right nz,h1,h2,priorM_tableAtM (mapStep f) rho (lt_cons_tail x xs)] <;> rfl

theorem mapAt_length (f : PR 2) (w rho : M) :
    at1 lenPR (mapAtM f w rho) = at1 lenPR w := by
  let g1 : PR 2 := one lenPR (mapVec f)
  let g2 : PR 2 := one lenPR (.proj 0)
  have eq1 (x : M) : at2 g1 x rho = at1 lenPR (mapAtM f x rho) := by
    unfold at2 g1
    rw [oneE] <;> rfl
  have eq2 (x : M) : at2 g2 x rho = at1 lenPR x := by
    unfold at2 g2
    rw [oneE,Equations.proj] <;> rfl
  have res := list_induction_eq g1 g2 rho
    (by rw [eq1,eq2,mapAt_Z,lenPR_Z])
    (fun a xs ih => by
      rw [eq1,eq2] at ih ⊢
      rw [mapAt_cons,lenPR_cons,lenPR_cons,ih]) w
  rwa [eq1,eq2] at res

theorem mapAt_lookup (f : PR 2) (rho : M) {F i : M}
    (fit : i <ₚ at1 lenPR F) :
    valAtM i (mapAtM f F rho) = at2 f (valAtM i F) rho := by
  have tailMap : ∀ k : M, run tailPR k (mapAtM f F rho) = mapAtM f (run tailPR k F) rho := by
    refine Model.induction (fun k => run tailPR k (mapAtM f F rho) = mapAtM f (run tailPR k F) rho)
      (by unfold mapAtM run; pra_matrix) ?_ ?_
    · rw [runZ,runZ]
    · intro k ih
      rw [runS,runS,ih,tail_model,tail_model]
      by_cases h : run tailPR k F = Z
      · rw [h,mapAt_Z,tail_zero,mapAt_Z]
      · conv => lhs; rw [← cons_eta (run tailPR k F) h,mapAt_cons,tailCons]
  rw [valAtM,valAtM,tailMap i]
  have hnz : run tailPR i F ≠ Z := run_tail_ne_zero fit
  conv => lhs; rw [← cons_eta (run tailPR i F) hnz,mapAt_cons,headCons]

def signMapPR : PR 2 := signPR (.proj 0) (.proj 1)
def frameAtPR : PR 2 := mapVec signMapPR

theorem selected_signed_paint (rho : M) {F i : M} (fit : i <ₚ at1 lenPR F) :
    valAtM i (at2 frameAtPR F rho) = at2 signMapPR (valAtM i F) rho :=
  mapAt_lookup signMapPR rho fit

/-- The endpoint constructor actually used by every signed arithmetic hypothesis. -/
theorem termPaint_eq (x y rho : M) :
    at2 StockIndexedUnifiedPRRawPaint.paintPR (eEqM x y) rho =
      eEqM (at2 StockIndexedUnifiedPRRawPaint.paintPR x rho)
        (at2 StockIndexedUnifiedPRRawPaint.paintPR y rho) := by
  let f := StockIndexedUnifiedPRRawPaint.paintStep
  let d := eEqM x y
  change at2 (appendAt f) d rho = _
  rw [appendAt_eq]
  let t := at2 (tableAt f) d rho
  let a := push d (push t (push rho Fin.elim0))
  change eval f a = _
  have a0 : eval (.proj 0 : PR 3) a = d := by rw [Equations.proj]; rfl
  have a1 : eval (.proj 1 : PR 3) a = t := by rw [Equations.proj]; rfl
  have a2 : eval (.proj 2 : PR 3) a = rho := by rw [Equations.proj]; rfl
  have dt : fieldM d 0 = lit 8 := fieldM_node2_0 8 x y
  have dx : fieldM d 1 = x := fieldM_node2_1 8 x y
  have dy : fieldM d 2 = y := fieldM_node2_2 8 x y
  have sx : x <ₚ d := by rw [← dx]; exact fieldM_lt_any (node2M_ne_zero _ _ _) 1
  have sy : y <ₚ d := by rw [← dy]; exact fieldM_lt_any (node2M_ne_zero _ _ _) 2
  simp only [f,StockIndexedUnifiedPRRawPaint.paintStep,pMatchIte,fieldE,a0,dt,
    ite_eq_right (lit_ne (by decide : 8 ≠ 0)),ite_eq_right (lit_ne (by decide : 8 ≠ 3)),
    ite_eq_right (lit_ne (by decide : 8 ≠ 4)),ite_eq_right (lit_ne (by decide : 8 ≠ 5)),
    ite_eq_right (lit_ne (by decide : 8 ≠ 6)),ite_true,node2E,priorE,a1,dx,dy]
  rw [priorM_tableAtM f rho sx,priorM_tableAtM f rho sy] <;> rfl

theorem signPaint_eq (x y rho : M) :
    at2 signMapPR (sPosM (eEqM x y)) rho =
      sPosM (eEqM (at2 StockIndexedUnifiedPRRawPaint.paintPR x rho)
        (at2 StockIndexedUnifiedPRRawPaint.paintPR y rho)) := by
  unfold at2 signMapPR signPR
  simp only [push_model,twoE,fieldE,Equations.proj,Equations.zero]
  change consN (fieldM (sPosM (eEqM x y)) 0)
    (consN (at2 StockIndexedUnifiedPRRawPaint.paintPR
      (fieldM (sPosM (eEqM x y)) 1) rho) Z) = _
  rw [sPosM,fieldM_node1_0,fieldM_node1_1,termPaint_eq] <;> rfl

theorem signPaint_negEq (x y rho : M) :
    at2 signMapPR (sNegM (eEqM x y)) rho =
      sNegM (eEqM (at2 StockIndexedUnifiedPRRawPaint.paintPR x rho)
        (at2 StockIndexedUnifiedPRRawPaint.paintPR y rho)) := by
  unfold at2 signMapPR signPR
  simp only [push_model,twoE,fieldE,Equations.proj,Equations.zero]
  change consN (fieldM (sNegM (eEqM x y)) 0)
    (consN (at2 StockIndexedUnifiedPRRawPaint.paintPR
      (fieldM (sNegM (eEqM x y)) 1) rho) Z) = _
  rw [sNegM,fieldM_node1_0,fieldM_node1_1,termPaint_eq] <;> rfl

theorem rawFrameMap (F rho : M) : FrameMap
    (fun a => at2 signMapPR a rho) F (at2 frameAtPR F rho) :=
  ⟨mapAt_length signMapPR F rho,fun _ fit => selected_signed_paint rho fit⟩

end StockSponsor.PRA.Anchored
#print axioms StockSponsor.PRA.Anchored.mapAt_cons
#print axioms StockSponsor.PRA.Anchored.mapAt_length
#print axioms StockSponsor.PRA.Anchored.mapAt_lookup
#print axioms StockSponsor.PRA.Anchored.signPaint_eq
#print axioms StockSponsor.PRA.Anchored.signPaint_negEq
#print axioms StockSponsor.PRA.Anchored.rawFrameMap
