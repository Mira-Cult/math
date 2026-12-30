import StockD4BotRender
import StockD4ScopedTerminal

/-! The original Stock BotL chooses the positive bottom immediately after the
actual ordered guard prefix, with the historical halt Plan. Only recursive
canonical signed-frame acceptance is supplied to the stronger variant. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4BotRoof
open Bridge Code StockSponsor.PRA
open StockD4OldRootSigned (rootG FmPR pMap nMap roof_bytes)
open StockD4LeafInfer (tagWord single botCode)
open StockSponsor.Static.Occurrence (target)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockD4OriginalTerminal (botSeat)
open StockModelOrderedCat (size len_app lookupAfter cat_is_app)
open StockD4CodeHeader (mk mkPR plan)
variable {M : Type} [Ops M] [Model M]

theorem roof (p c b : M) (tag : tagWord p = lit 1) :
    let w := pairN p (pairN c b)
    at1 target.out.pr w = StockRawAppend.app (at1 rootG w) (consN (sPosM eBotM) Z) := by
  intro w
  have src := StockD4LeafInfer.bot_actual p c b tag
  have flds := StockD4IdRoof.seq_fields w _ _ src
  rw [roof_bytes,flds.1,flds.2,single,StockModelPackedMap.cons,
    StockModelPackedMap.nil,StockModelPackedMap.nil,StockModelEmptyGuardRoster.binary_m]
  have pos := StockD4IdRoof.sgn_eval p c b (lit botCode) false
  change at1 pMap (pairN (lit botCode) w) = sPosM (at1 FmPR (pairN (lit botCode) b)) at pos
  rw [pos,StockD4BotRender.exact,cat_is_app,cat_is_app,StockModelOrderedCat.app_assoc,
    StockRawAppend.app_cons,StockRawAppend.app_zero]

theorem port (p c b : M) (tag : tagWord p = lit 1) :
    let w := pairN p (pairN c b)
    let F := at1 target.out.pr w
    let i := at1 botSeat w
    i <ₚ at1 lenPR F ∧ valAtM i F = sPosM eBotM := by
  intro w F i
  have fi : F = StockRawAppend.app (at1 rootG w) (consN (sPosM eBotM) Z) := roof p c b tag
  have ix : i = size (at1 rootG w) := StockD4GuardWidth.bot_width w
  rw [fi,ix]
  have n : at1 lenPR (StockRawAppend.app (at1 rootG w) (consN (sPosM eBotM) Z)) =
      S (size (at1 rootG w)) := by
    change size (StockRawAppend.app (at1 rootG w) _) = _
    rw [len_app,StockModelOrderedCat.size_cons,StockModelOrderedCat.size_zero,addS,addZ]
  rw [n]
  refine ⟨leR _,?_⟩
  rw [← addZ (size (at1 rootG w)),lookupAfter,valAtM_cons_Z]

def asm : PR 1 := mkPR target.out.pr StockSponsor.Static.planPR (pNode1 10 botSeat)

theorem emitted (p c b : M) :
    let w := pairN p (pairN c b)
    let F := at1 target.out.pr w
    let i := at1 botSeat w
    at1 asm w = mk F (at1 StockSponsor.Static.planPR w) (node1M 10 i) := by
  intro w F i
  change eval asm (push w Fin.elim0) = _
  unfold asm
  rw [StockD4CodeHeader.packed,pNode1E]
  rfl

theorem actual (p c b : M) (tag : tagWord p = lit 1)
    (ready : at1 StockD4FrameSort.frameOk (at1 target.out.pr (pairN p (pairN c b))) = O) :
    let w := pairN p (pairN c b)
    at2 StockD4ScopedFamilyCode.codeOk (at1 asm w) (at1 target.out.pr w) = O ∧
      plan (at1 asm w) = at1 StockSponsor.Static.planPR w := by
  intro w
  let F := at1 target.out.pr w
  let i := at1 botSeat w
  have ht : at1 StockSponsor.Static.Rules.opcode w = lit 1 := by
    rw [StockModelCompilerZero.opcode]
    exact tag
  have p0 := StockD4OriginalTerminal.bot_plan w ht
  have fields := port p c b tag
  rw [emitted p c b,StockD4CodeHeader.plan_mk]
  constructor
  · rw [p0]
    exact StockD4ScopedTerminal.bot_here F i ready fields.1 fields.2
  · rfl

#print axioms roof
#print axioms port
#print axioms actual
end Aperture.PRA.StockD4BotRoof
