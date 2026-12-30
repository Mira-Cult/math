import StockD4LeafInfer
import StockD4OldRootSigned
import StockModelCompilerZero

/-! The actual old guarded source formula compiler's BOTTOM return at an
arbitrary model-valued nominal scope. Reuses its real dispatcher and
one-step terminal/idle equations; no standardization of the scope. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockD4BotRender
open Bridge Code StockSponsor.PRA
open StockSponsor.Static
open StockModelStaticDispatch (label chosen_entry chosen_return)
open StockModelCutSecondCall (pure_return)
open StockModelStaticPlanTick (launch returned idle)
open StockModelCutTurnShape (pureSend)
open StockModelEmptyGuardRoster (one_m first_m src_m)
open StockD4OldRootSigned (FmPR)
open StockD4LeafInfer (botCode)
variable {M : Type} [Ops M] [Model M]

abbrev rules := StockSponsor.Static.Scope.formulas
def menu : List Branch :=
  [(FmRec.botCase rules).box,(FmRec.eqCase rules).box,(FmRec.memCase rules).box,(FmRec.negCase rules).box,
   (FmRec.impCase rules).box,(FmRec.andCase rules).box,(FmRec.orCase rules).box,
   (FmRec.allCase rules).box,(FmRec.exCase rules).box]
def entryTag : PR 1 := readTag (left (.proj 0))
def table : Branch := dispatch entryTag menu
def arm : Branch := (FmRec.botCase rules).box

theorem program : FmPR = Code.right
    (two (StockIndexedUnifiedPRScaffold.iteratePR (tick table.entry table.turn))
      (one (period table.bound) (inc (one first (.proj 0))))
      (pair (consCode table.entry (constant 0)) (constant 0))) := rfl

theorem entry_arm : arm.entry = inc (pair (constant 7) (constant 0)) := rfl
theorem turn_arm : arm.turn = pureSend := rfl
theorem source_bot_code : botCode = 1 := rfl
theorem target_bot_code : (eBotM : M) = lit (StockSponsor.Static.code (.bot : RichGentzen.E)) := by
  unfold eBotM node0M
  rw [show (Z : M) = lit 0 from rfl,StockD4OldRootSigned.cons_lit]
  rfl

theorem exact (b : M) : at1 FmPR (pairN (lit botCode) b) = eBotM := by
  let w := pairN (lit botCode) b
  let n := at1 (period table.bound) (S (F w))
  let v := push w Fin.elim0
  have v0 : v 0 = w := rfl
  have model : at1 FmPR w = G (run (tick table.entry table.turn) n (launch table.entry w Z)) := by
    rw [program]
    change eval _ v = _
    unfold Code.right Code.consCode
    simp only [oneE,twoE,incE,pairE,Equations.proj,v0,fE,gE,constE,StockSponsor.PRA.lit_zero]
    rfl
  have tag : at1 entryTag w = lit 0 := by
    change eval entryTag v = lit 0
    unfold entryTag readTag Code.left
    rw [headE,oneE,Equations.proj,v0,fE]
    change head (F w) = lit 0
    unfold w
    rw [fstPair,source_bot_code,StockSponsor.PRA.lit_one]
    change F (P (S Z)) = Z
    rw [predS,fstZ]
  have hA : at1 arm.entry w = eBotM := by
    rw [entry_arm]
    change eval _ v = _
    rw [incE,pairE,constE,constE,StockSponsor.PRA.lit_zero]
    rfl
  have e0 : at1 table.entry w = label 0 (eBotM : M) := by
    change at1 (dispatch entryTag menu).entry w = _
    rw [chosen_entry menu 0 entryTag arm w tag rfl,hA]
  have rA : at1 arm.turn (pairN (eBotM : M) Z) = pairN Z eBotM := by
    rw [turn_arm]
    exact pure_return _ _
  have e1 : at1 table.turn (pairN (at1 table.entry w) Z) = pairN Z (eBotM : M) := by
    rw [e0]
    exact chosen_return menu 0 entryTag arm _ _ _ rfl rA
  have st : run (tick table.entry table.turn) O (launch table.entry w Z) = pairN Z (eBotM : M) := by
    change run _ (S Z) _ = _
    rw [runS,runZ]
    exact returned _ _ _ _ _ _ e1
  have room : (O : M) ≤ₚ n := by
    unfold n
    rw [StockModelStaticQuota.period_succ]
    exact leSucc (leZ _)
  rw [model,Aperture.PRA.pad st (idle _ _ _) room,sndPair]

#print axioms exact
end Aperture.PRA.StockD4BotRender
