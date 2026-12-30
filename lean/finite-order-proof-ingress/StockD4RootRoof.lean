import StockSponsorPRACells
import StockD4CodeHeader
import StockModelRootCutBoundary
import StockModelFullRootCmd
import StockLegacyInitGate

/-! Exact d4cf initial signed bracket from the genuine legacy contradiction.
The static proof decoder is an input to initRoot only until its compiler is
verified; badness and canonical row sign do not depend on that decoder. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4RootRoof
open Bridge Code
open StockSponsor.PRA
open StockWordFields (const_model)
open StockModelFullRootCmd (mk_run)
open StockLegacyRootCursor (expr equation signPR)
open StockIndexedUnifiedPRPaint (pushPR)
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def named : RichGentzen.E → M
  | .p s n => ePM (lit s) (lit n)
  | .slot n => node1M 1 (lit n)
  | .zero => eZeroM
  | .succ a => eSuccM (named a)
  | .add a b => eAddM (named a) (named b)
  | .mul a b => eMulM (named a) (named b)
  | .abs s a => eAbsM (lit s) (named a)
  | .bot => eBotM
  | .eq a b => eEqM (named a) (named b)
  | .ap a b => eApM (named a) (named b)
  | .neg a => eNegM (named a)
  | .conj a b => eConjM (named a) (named b)
  | .all s a => eAllM (lit s) (named a)

theorem expr_eval {k : Nat} (a : RichGentzen.E) (v : Fin k → M) : eval (expr a) v = named a := by
  induction a <;> simp_all only [expr,named,mk_run,List.map_cons,List.map_nil,const_model] <;> rfl

def rootM : M := consN (sNegM (named equation)) Z
def rootPR : PR 1 := pushPR signPR .zero
def initRoot (load : PR 1) : PR 1 := pair rootPR load

theorem root_eval (p : M) : at1 rootPR p = rootM := by
  unfold at1 rootPR signPR
  rw [StockWordFields.push_model,Equations.zero,mk_run,rootM]
  simp only [List.map_cons,List.map_nil,expr_eval]
  rfl

theorem init_eval (load : PR 1) (p : M) :
    at1 (initRoot load) p = pairN rootM (at1 load p) := by
  unfold at1 initRoot
  rw [pairE]
  change pairN (at1 rootPR p) (at1 load p) = _
  rw [root_eval]
  rfl

theorem guarded_bad :
    rawBadM (named equation : M) = O := by
  change rawBadM (eConjM _ (eConjM _ (eEqM eZeroM (eSuccM eZeroM))) : M) = O
  have e : rawBadM (eEqM (eZeroM : M) (eSuccM eZeroM)) = O := by
    rw [rawBadM_eq,valM_zero,valM,badInfo_succ,fstPair,valM_zero,ite_eq_right (show (Z : M) ≠ S Z from zeroNeOne)]
  have n0 : rawBadM (named (RichGentzen.E.number .zero) : M) = Z := rawBadM_all _ _
  have n1 : rawBadM (named (RichGentzen.E.number (.succ .zero)) : M) = Z := rawBadM_all _ _
  change rawBadM (eConjM (named (RichGentzen.E.number .zero))
    (eConjM (named (RichGentzen.E.number (.succ .zero))) (eEqM eZeroM (eSuccM eZeroM))) : M) = O
  rw [rawBadM_conj,rawBadM_conj,e,n0,n1,condZ,condZ]

theorem init_bad (load : PR 1) (p : M) : badRoofM (F (at1 (initRoot load) p)) = O := by
  rw [init_eval,fstPair,rootM,badRoofM_cons,badRowM_neg,guarded_bad,badRoofM_Z]
  exact condS _ _ _

theorem init_canon (load : PR 1) (p m : M)
    (h : memM m (F (at1 (initRoot load) p)) = O) : m = sNegM (fieldM m 1) := by
  rw [init_eval,fstPair,rootM,memM_cons,memM_Z] at h
  have e : sNegM (named equation) = m := ite_one_iff.mp h
  rw [← e,sNegM,fieldM_node1_1]
  rfl

theorem seed_price (load : PR 1) (p : M)
    (hp : at1 StockSponsorOriginalRawProof.provesPR p = O)
    (plan : at1 StockD4CodeHeader.planPR (at1 load p) =
      at1 StockSponsorOriginalImage.planRootPR (StockModelRootCutBoundary.cfg p))
    (seat : seatsM (rootM : M) = StockModelRootSponsorImage.seedStore (StockModelRootCutBoundary.cfg p)) :
    at2 StockSponsor.Number.fillPR (at1 StockD4CodeHeader.planPR (G (at1 (initRoot load) p)))
      (seatsM (F (at1 (initRoot load) p))) = at1 StockSponsor.Number.closedPR p := by
  rw [init_eval,fstPair,sndPair,plan,seat,← StockModelRootSponsorImage.seed_price,
    ← StockLegacyInitGate.initial_price p hp,
    StockLegacyInitGate.quote_init _ (StockLegacyInitGate.initial_ok _ hp),
    StockLegacyInitGate.id_from_seed]
  rfl

#print axioms init_bad
#print axioms init_canon
#print axioms seed_price
end Aperture.PRA.StockD4RootRoof
