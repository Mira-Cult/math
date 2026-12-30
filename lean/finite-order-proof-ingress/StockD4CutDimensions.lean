import StockD4GuardWidth
import StockModelCutRootSequent
import StockModelCutInference

/-! Exact historical Cut routing dimensions at an arbitrary valid source
occurrence.  No singleton-root or empty lexical scope restriction. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4CutDimensions
open Bridge Code StockSponsor.PRA
open StockSponsor.Static (Rep)
open StockSponsor.Static.Occurrence (inputWord inferAt)
open StockSponsor.Static.Rules (At Return mkCut)
open StockD4OldRootSigned (c_eval rootG)
open StockD4GuardWidth (head_len keys_congr)
open StockModelOrderedCat (size)
open StockModelEmptyGuardRoster (one_m src_m first_m second_m)
open StockModelCutRootRoutes (guards ant suc)
open StockModelCutRootSequent (qRaw q_model ant_syntax suc_syntax)
open StockModelCutFirstCall (sceneRaw)
open StockModelCutInference (seqM fields)
open StockWordFields (nth)
open StockIndexedUnifiedPRRawRoles (lenPR)
variable {M : Type} [Ops M] [Model M]

def gCtx := ((At.scenePR (shape:=mkCut)).param (Return × Return)).first

theorem context (l r p c b : M) :
    at1 gCtx.out.pr (pairN (pairN l r) (pairN p (pairN c b))) = c := by
  let w := pairN p (pairN c b)
  change at1 (one first (one (one sceneRaw (.proj 0)) (one second (.proj 0))))
    (pairN (pairN l r) w) = _
  simp only [one_m,src_m,first_m,second_m,sndPair]
  change F (at1 sceneRaw w) = c
  unfold sceneRaw at1
  rw [pairE,fstPair]
  exact c_eval p c b

theorem exact (l r p c b X Y : M)
    (infer : at1 inferAt.out.pr (pairN p (pairN c b)) = seqM X Y) :
    let w := pairN p (pairN c b)
    let rr := pairN (pairN l r) w
    at1 guards rr = size (at1 rootG w) ∧ at1 ant rr = size X ∧ at1 suc rr = size Y := by
  intro w rr
  have q : at1 qRaw rr = seqM X Y := (q_model l r p c b).trans infer
  have gc : at1 gCtx.out.pr rr = c := context l r p c b
  have dc : at1 inputWord.second.first.out.pr w = c := c_eval p c b
  constructor
  · change at1 (one lenPR (Rep.Scope_header Rep.nil gCtx).out.pr) rr = _
    rw [one_m]
    change size (at1 (Rep.Scope_header Rep.nil gCtx).out.pr rr) =
      size (at1 (inputWord.second.second.Scope_header inputWord.second.first).out.pr w)
    rw [head_len,head_len,keys_congr gCtx inputWord.second.first rr w (gc.trans dc.symm)]
  · constructor
    · let v := push rr Fin.elim0
      change eval ant v = _
      rw [ant_syntax,oneE,StockWordFields.field_model]
      change size (nth (at1 qRaw rr) 0) = _
      rw [q,(fields _ _).1]
    · let v := push rr Fin.elim0
      change eval suc v = _
      rw [suc_syntax,oneE,StockWordFields.field_model]
      change size (nth (at1 qRaw rr) 1) = _
      rw [q,(fields _ _).2]

#print axioms exact
end Aperture.PRA.StockD4CutDimensions
