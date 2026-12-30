import StockSponsorPRADelayedCutGeometry

/-!
**Search terms** · Cut assembly | rerooted calls | delayed thinning | exact historical plan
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

open StockModelCutSource (cutWord parsed_cut)
open StockModelSourceGrammar (Parsed)
open StockModelCutCompilerInduction (replyPacket)
open StockModelCutBillShape (lroute rroute)
open StockD4CutAssemble (pivotPR buildPR)
open StockD4CodeIntro (lt_node3_2)

theorem thin_here (F D is c : M) (route : Routes is F D) (hc : at2 baseOk c D = O) :
    at2 baseOk (StockD4CutAssemble.wrap F (frame c) is c) F = O := by
  let b := thinM is (plan c)
  let i := node3M 0 is D c
  have e := ((base_iff ..).mp hc).1
  rw [e]
  apply base_intro (planReserveM_nz _)
  rw [chosen,instr_mk,fieldM_node3_0]
  simp [table,StockD4CodeMux.branches,StockD4CodeMux.select,lit_eq_iff]
  apply (StockD4CodeThin.thin_eval _ _).mpr
  rw [instr_mk,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,frame_mk,plan_mk]
  have low : c <ₚ i := lt_node3_3 0 is D c
  exact ⟨route.1,route.2,⟨leTrans low (leTrans (leStep i) (lt_node3_3 201 F b i)),hc⟩,rfl⟩

theorem cut_here (F a l r : M)
    (hl : at2 baseOk l (consN (sNegM a) F) = O)
    (hr : at2 baseOk r (consN (sPosM a) F) = O) :
    at2 baseOk (mk F (cutM (plan l) (plan r)) (node3M 1 a l r)) F = O := by
  let b := cutM (plan l) (plan r)
  let i := node3M 1 a l r
  apply base_intro (planReserveM_nz _)
  rw [chosen,instr_mk,fieldM_node3_0]
  simp [table,StockD4CodeMux.branches,StockD4CodeMux.select,lit_eq_iff]
  apply (StockD4CodeBasicGeneral.cut_eval _ _).mpr
  rw [instr_mk,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,frame_mk,plan_mk]
  have low := leTrans (leStep i) (lt_node3_3 201 F b i)
  exact ⟨⟨leTrans (lt_node3_2 1 a l r) low,hl⟩,⟨leTrans (lt_node3_3 1 a l r) low,hr⟩,rfl⟩

theorem fetched {w arm v x : M} (h : previous baseOk w arm v)
    (e : at2 StockModelCompilerAtlas.askAt w arm = S x) : wanted baseOk x v := by
  have q := h.2
  rw [e,predS] at q
  exact q (Equations.nz _)

theorem cutRow (p c b l r : M) (parse : Parsed .proof p) (tag : Aperture.PRA.head p = lit 8)
    (live : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z)
    (left : previous baseOk (pairN p (pairN c b)) Z l)
    (right : previous baseOk (pairN p (pairN c b)) O r) :
    let w := pairN p (pairN c b)
    wanted baseOk w (at3 buildPR w l r) := by
  obtain ⟨A,L,R,rfl,_⟩ := parsed_cut p parse tag
  intro w
  let F := at1 target.out.pr w
  let a := at1 pivotPR w
  let rr := replyPacket w (plan l) (plan r)
  let li := at1 lroute rr
  let ri := at1 rroute rr
  have ask := StockD4RootCutGeometry.asks A L R c b
  have hl := fetched left ask.1
  have hr := fetched right ask.2
  have eq := StockD4CutAssemble.plan_eq A L R c b l r parse hl.2 hr.2
  change at1 Static.planPR w = cutM (thinM li (plan l)) (thinM ri (plan r)) at eq
  have routes : Routes li (consN (sNegM a) F) (at1 target.out.pr (pairN L (pairN c b))) ∧
      Routes ri (consN (sPosM a) F) (at1 target.out.pr (pairN R (pairN c b))) :=
    cut_routes A L R c b _ _ parse live
  have joined := cut_here F a _ _ (thin_here _ _ _ _ routes.1 hl.1) (thin_here _ _ _ _ routes.2 hr.1)
  unfold wanted
  rw [StockD4CutAssemble.emitted,plan_mk,eq]
  unfold StockD4CutAssemble.wrap at joined
  rw [plan_mk,plan_mk] at joined
  exact ⟨joined,rfl⟩

#print axioms thin_here
#print axioms cutRow
end StockSponsor.PRA.Delayed
