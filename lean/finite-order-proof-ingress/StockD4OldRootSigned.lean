import StockModelStandardPart
import StockD4RootRoof
import StockModelCutRootSequent
import StockModelCutRootParent
import StockModelSourceAdmission
import StockModelEmptyGuardRoster

/-! The standard parameter used below is the one fixed contradiction formula
(or output syntax), never the arbitrary model-valued proof or context. After
source inference supplies that exact result, the symbolic PR translator can
be lifted on this fixed standard substructure without evaluating enormous
unary constants or treating a nonstandard proof as host Nat. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4OldRootSigned
open Bridge Code
open StockSponsor.PRA
open StockSponsor.Static (Rep Scope Occurrence Calc)
open StockSponsor.Static.Occurrence (inputWord inferAt target)
open StockSponsorOriginalRawProof (goalPR codeGoal provesPR)
open StockModelRootCutBoundary (cfg)
open StockSponsorOriginalImageBase (rootAddress)
open StockIndexedUnifiedBadTotal (contradiction)
open StockModelStandardPart (eval_lit unary_lit)
open StockModelEmptyGuardRoster (one_m two_m src_m first_m second_m binary_m)
open StockIndexedUnifiedPRScaffold (vec)
open StockIndexedUnifiedPRArithmetic (field)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockSponsor.Graph.Numeric (cat)
open StockModelPackedMap (nil cons)
open StockModelStaticList2 (rev_nil)
open StockD4RootRoof (rootM named)
variable {M : Type} [Ops M] [Model M]

def fixedFormula : Z3Source.Fm := .eq .nat (.num .zero) (.num (.succ .zero))
def sourceEqM : M := at1 StockSponsorOriginalRawProof.equation Z

theorem equation_constant (p : M) : at1 StockSponsorOriginalRawProof.equation p = (sourceEqM : M) := by
  unfold sourceEqM at1 StockSponsorOriginalRawProof.equation StockSponsorOriginalRawProof.zeroTerm
    StockSponsorOriginalRawProof.oneTerm StockSponsorOriginalRawProof.constructor
  simp only [StockSponsorOriginalRawProof.packed,StockWordFields.push_model,incE,pairE,constE,Equations.zero]

theorem goal_shape (p : M) :
    at1 goalPR p = S (consN Z (consN (consN (sourceEqM : M) Z) Z)) := by
  let v := push p Fin.elim0
  change eval goalPR v = _
  simp only [goalPR,StockSponsorOriginalRawProof.packed,incE,StockWordFields.push_model,Equations.zero]
  change S (consN Z (consN (consN (at1 StockSponsorOriginalRawProof.equation p) Z) Z)) = _
  rw [equation_constant]

theorem equation_lit : (sourceEqM : M) = lit (StockSponsor.Static.code fixedFormula) := by
  unfold sourceEqM
  rw [show (Z : M) = lit 0 from rfl,unary_lit]
  have q : Aperture.Code.unary StockSponsorOriginalRawProof.equation 0 = StockSponsor.Static.code fixedFormula := by
    unfold StockSponsorOriginalRawProof.equation StockSponsorOriginalRawProof.zeroTerm StockSponsorOriginalRawProof.oneTerm
    simp only [StockSponsorOriginalRawProof.constructor_run,List.map_cons,List.map_nil]
    rfl
  exact congrArg (fun n => (lit n : M)) q

theorem root_front_param (p x : M) (h : at1 provesPR p = O) (g : at1 goalPR p = S x) :
    let w := at1 rootAddress (cfg p)
    at1 inferAt.out.pr w = x := by
  unfold cfg
  rw [StockModelRootPlanAt.rootAddress_exact]
  change at1 inferAt.out.pr (pairN (StockWordFields.nth (at1 StockIndexedSourcePRSupportRoot.supportRoot p) 1)
    (pairN (StockWordFields.nth (at1 StockIndexedSourcePRSupportRoot.supportRoot p) 0) Z)) = _
  have rootId := StockModelRootCutBoundary.root_id p
  unfold cfg at rootId
  rw [rootId,StockOriginalLaunchIngress.actual_root,StockModelCutRootSequent.infer_model]
  have q := (StockModelSourceAdmission.accepted_inference p h).1
  have a : StockWordFields.nth (StockOriginalLaunchIngress.root p) 0 =
      StockOriginalLaunchIngress.emptyCtx (StockOriginalLaunchIngress.width p) := headCons _ _
  rw [a]
  change at1 StockIndexedSourcePRInferRoot.wholeInfer (StockOriginalLaunchIngress.root p) = _
  exact Equations.inj _ x (q.trans g)

theorem root_front (p : M) (h : at1 provesPR p = O) :
    let w := at1 rootAddress (cfg p)
    at1 inferAt.out.pr w = consN Z (consN (consN (sourceEqM : M) Z) Z) :=
  root_front_param p _ h (goal_shape p)

theorem pair_lit (x y : Nat) : pairN (lit x : M) (lit y) = lit (Aperture.Batch.encode x y) := by
  let v : Fin 2 → Nat := Bridge.cons x (Bridge.cons y Fin.elim0)
  have q := eval_lit (M:=M) (pair (.proj 0) (.proj 1) : PR 2) v
  rw [pairE,Equations.proj,Equations.proj] at q
  have v0 : v 0 = x := rfl
  have v1 : v 1 = y := rfl
  have act : (pair (.proj 0) (.proj 1) : PR 2).eval v = Aperture.Batch.encode x y := by
    rw [Aperture.Code.runPair]
    rfl
  rw [v0,v1,act] at q
  exact q

theorem cons_lit (x y : Nat) :
    consN (lit x : M) (lit y) = lit (Aperture.Batch.encode x y + 1) := by
  unfold consN
  rw [pair_lit]
  rfl

theorem named_lit (a : RichGentzen.E) :
    (named a : M) = lit (StockIndexedUnifiedPRPaint.termWord a) := by
  let v := push (Z : M) Fin.elim0
  have r := StockD4RootRoof.expr_eval a v
  have q := unary_lit (M:=M) (StockLegacyRootCursor.expr a) 0
  change eval (StockLegacyRootCursor.expr a) v = lit ((StockLegacyRootCursor.expr a).eval (Bridge.cons 0 Fin.elim0)) at q
  rw [StockLegacyRootCursor.expr_run] at q
  exact r.symm.trans q

theorem field_lit (i n : Nat) :
    fieldM (lit n : M) i = lit (Aperture.Code.unary (field (.proj 0) i) n) := by
  have q := unary_lit (M:=M) (field (.proj 0) i) n
  have v : push (lit n : M) Fin.elim0 0 = lit n := rfl
  simpa only [at1,fieldE,Equations.proj,v] using q

def FmPR : PR 1 := (StockSponsor.Static.FmRec.run Scope.formulas).out.pr

theorem formula_standard : Aperture.Code.unary FmPR
    (Aperture.Batch.encode (StockSponsor.Static.code fixedFormula) 0) =
      StockIndexedUnifiedPRPaint.termWord StockLegacyRootCursor.equation := by
  have q := (StockSponsor.Static.FmRec.run Scope.formulas).out.run (fixedFormula,([] : StockSponsor.Static.Scope))
  exact q

theorem formula_model :
    at1 FmPR (pairN (lit (StockSponsor.Static.code fixedFormula) : M) Z) =
       named StockLegacyRootCursor.equation := by
  rw [show (Z : M) = lit 0 from rfl,pair_lit,unary_lit,formula_standard,named_lit]

theorem c_eval (p c t : M) :
    at1 inputWord.second.first.out.pr (pairN p (pairN c t)) = c := by
  change at1 (one first (one Code.second (.proj 0))) _ = _
  have h : at1 (.proj 0) (pairN p (pairN c t)) = pairN p (pairN c t) := src_m _
  rw [one_m,one_m,h,first_m,second_m,sndPair,fstPair]

theorem s_eval (p c t : M) :
    at1 inputWord.second.second.out.pr (pairN p (pairN c t)) = t := by
  change at1 (one Code.second (one Code.second (.proj 0))) _ = _
  rw [one_m,one_m,src_m,second_m,second_m,sndPair,sndPair]

def aPR : PR 1 := inferAt.Seq_ant.out.pr
def sPR : PR 1 := inferAt.Seq_suc.out.pr
def nMap : PR 1 := let l := inputWord.second.second
  ((l.param Z3Source.Fm).Scope_expression (StockSponsor.Static.Rep.item (A:=Z3Source.Fm) Occurrence.key)).Signed_neg.out.pr
def pMap : PR 1 := let l := inputWord.second.second
  ((l.param Z3Source.Fm).Scope_expression (StockSponsor.Static.Rep.item (A:=Z3Source.Fm) Occurrence.key)).Signed_pos.out.pr
def rootG : PR 1 := (inputWord.second.second.Scope_header inputWord.second.first).out.pr

theorem a_model (w : M)
    (h : at1 inferAt.out.pr w = consN Z (consN (consN (sourceEqM : M) Z) Z)) :
    at1 aPR w = Z := by
  let v := push w Fin.elim0
  change eval (field inferAt.out.pr 0) v = _
  rw [fieldE]
  change fieldM (at1 inferAt.out.pr w) 0 = _
  rw [h,fieldM_cons_zero]

theorem s_model (w : M)
    (h : at1 inferAt.out.pr w = consN Z (consN (consN (sourceEqM : M) Z) Z)) :
    at1 sPR w = consN (sourceEqM : M) Z := by
  let v := push w Fin.elim0
  change eval (field inferAt.out.pr 1) v = _
  rw [fieldE]
  change fieldM (at1 inferAt.out.pr w) 1 = _
  rw [h,fieldM_cons_succ,fieldM_cons_zero]

theorem n_eval (x p c : M) :
    at1 nMap (pairN x (pairN p (pairN c Z))) = sNegM (at1 FmPR (pairN x Z)) := by
  let v := push (pairN x (pairN p (pairN c (Z : M)))) Fin.elim0
  have v0 : v 0 = pairN x (pairN p (pairN c Z)) := rfl
  change eval (pNode1 18 (one FmPR
    (pair (one first (.proj 0)) (one inputWord.second.second.out.pr (one Code.second (.proj 0)))))) v = _
  rw [pNode1E,oneE,pairE,oneE,Equations.proj,v0,fE,fstPair,oneE,oneE,Equations.proj,v0,gE,sndPair]
  change sNegM (at1 FmPR (pairN x (at1 inputWord.second.second.out.pr (pairN p (pairN c Z))))) = _
  rw [s_eval]

theorem cat_Z (x : M) : at2 cat Z x = x := by
  have e : at2 cat Z x = at2 StockSponsor.Graph.Numeric.rev (at2 StockSponsor.Graph.Numeric.rev Z Z) x := by
    unfold at2 cat
    simp only [twoE,Equations.proj,Equations.zero]
    rfl
  rw [e,rev_nil,rev_nil]

theorem roof_bytes (w : M) :
    at1 target.out.pr w =
      at2 cat (at2 cat (at1 rootG w) (at2 (mapVec (StockSponsor.Static.binary pMap)) (at1 aPR w) w))
        (at2 (mapVec (StockSponsor.Static.binary nMap)) (at1 sPR w) w) := by
  change at1 (two cat (two cat rootG (two (mapVec (StockSponsor.Static.binary pMap)) aPR (.proj 0)))
    (two (mapVec (StockSponsor.Static.binary nMap)) sPR (.proj 0))) w = _
  rw [two_m,two_m,two_m,two_m,src_m]

theorem roof (p : M) (h : at1 provesPR p = O) :
    at1 target.out.pr (at1 rootAddress (cfg p)) = (rootM : M) := by
  let c := StockWordFields.nth (cfg p) 0
  let w := pairN p (pairN c (Z : M))
  have f : at1 rootAddress (cfg p) = w := by
    rw [StockModelRootPlanAt.rootAddress_exact,StockModelRootCutBoundary.root_id]
  have infer : at1 inferAt.out.pr w = consN Z (consN (consN (sourceEqM : M) Z) Z) := by
    have x := root_front p h
    rw [f] at x
    exact x
  have z : at1 rootG w = Z := by
    apply StockModelEmptyGuardRoster.empty_header _ _ _ (StockOriginalLaunchIngress.width p)
    rw [c_eval]
    exact StockModelCutRootParent.root_context p
  rw [f,roof_bytes,z,a_model _ infer,s_model _ infer,StockModelPackedMap.nil,cat_Z,
    StockModelPackedMap.cons,StockModelPackedMap.nil,binary_m]
  unfold w
  rw [n_eval,equation_lit,formula_model,rootM,cat_Z]

#print axioms goal_shape
#print axioms formula_model
#print axioms roof
end Aperture.PRA.StockD4OldRootSigned
