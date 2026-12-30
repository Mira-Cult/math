import StockSponsorPRADelayedGuardShape
import StockSponsorPRADelayedPortPin
import StockSponsorPRADelayedAfterEigen

/-!
**Search terms** · pinned identity | checked suffix | fresh and universal reads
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

namespace Pin
open Static (Rep)
open RichGentzen (E Tree Br)
open Closing (proof shut Form fixed guard_shape)
open Numeric (held)
open Aperture.Code (left right constant)
open StockD4CodeHeader (mkPR packed)
open PortPeel (peel)
set_option maxHeartbeats 600000

theorem identity_val {X : Type} {u : X → Nat} {a : X → E} {C : X → Br}
    (p : Rep u a) (z : Rep u C) (w : M) :
    at1 (p.StockCanonicalSpec_identity z).out.pr w = proof (at1 p.out.pr w) Z (at1 z.out.pr w) := by
  unfold Rep.StockCanonicalSpec_identity
  erw [Rep_change_M,Rep_via_M,Rep_pair_M,Rep_pair_M,Rep_nil_M]
  rfl

def opened (s a D : M) := plugM (ePM s (brRoofM D)) Z a
def bothSigns (e D : M) := consN (sPosM e) (consN (sNegM e) D)

theorem identity_tail (s a D : M) (safe : Numeric.Safe O a) (form : Form a) :
    let n := brRoofM D
    let v := ePM s n
    let e := opened s a D
    ∃ t, proof (eAllM s a) Z D = trFreshM s a n (trAllTM s a v t) ∧
      treeCheckM t (bothSigns e D) = O := by
  intro n v e
  let H := bothSigns e D
  have nil : Closing.Named (Z : M) := foldrM_Z ..
  have eq : shut (consN v Z) Z a = e := by
    rw [← Closing.shut_more _ _ _ _ nil]; erw [fixed safe]
    rfl
  refine ⟨proof a (consN v Z) H,?_,?_⟩
  · rw [Closing.read_12 _ _ _ (by rw [eAllM,fieldM_node2_0])]
    simp only [eAllM,fieldM_node2_1,fieldM_node2_2,fixed safe]
    rfl
  apply Closing.correct _ _ _ form (Closing.named_more s n _ nil)
  · rw [eq]; exact Closing.inside ..
  · rw [eq]; exact memM_cons_tail (Closing.inside ..)

theorem reserve {D t : M} (ok : at2 baseOk t D = O) :
    at2 baseOk (mk D (planReserveM (plan t)) (node1M 14 t)) D = O := by
  apply base_intro (planReserveM_nz _)
  rw [chosen,instr_mk,fieldM_node1_0]
  simp [table,StockD4CodeMux.branches,StockD4CodeMux.select,lit_eq_iff]
  apply (StockD4CodeBasicGeneral.reserve_eval _ _).mpr
  rw [instr_mk,fieldM_node1_1,frame_mk,plan_mk]
  have lt := fieldM_lt_any (node1M_ne_zero 14 t) 1
  rw [fieldM_node1_1] at lt
  exact ⟨⟨leTrans lt (leTrans (leStep _) (lt_node3_3 201 _ _ _)),ok⟩,rfl⟩

#print axioms identity_tail
#print axioms reserve
#print axioms identity_val
end Pin
end StockSponsor.PRA.Delayed
