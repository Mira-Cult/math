import StockSponsorPRADelayedPinnedTail

/-!
**Search terms** · pinned guard emitter | subtree charge | universal reads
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

def slot : PR 1 := inc (left (.proj 0))
def arg : PR 1 := left (right (.proj 0))
def fee : PR 1 := right (right (.proj 0))
def sub : Shell := .custom fee (mkPR (.proj 3) (one fee (.proj 0)) (pNode1 16 (.proj 1)))
def sponsor := Shell.fam (constant 0) (Shell.inst slot arg sub)

def packet (k v x : M) := pairN k (pairN v x)

theorem good (s a D k t : M)
    (neg : Z <ₚ at1 lenPR D ∧ valAtM Z D = sNegM (eAllM s a))
    (pos : k <ₚ at1 lenPR D ∧ valAtM k D = sPosM (eAllM s a))
    (ok : treeCheckM t (bothSigns (opened s a D) D) = O) :
    let x := fromTreeM t (bothSigns (opened s a D) D)
    let w := packet k (ePM s (brRoofM D)) x
    Shell.Good sponsor w t Z D ∧
    at1 sponsor.bill w = familyM Z (extendM (S k) selectBodyM x) := by
  intro x w
  have j : at1 slot w = S k := by
    unfold at1 slot; rw [incE,leftE,Equations.proj]; exact congrArg S (fstPair ..)
  have u : at1 arg w = ePM s (brRoofM D) := by
    unfold at1 arg; rw [leftE,rightE,Equations.proj]; change F (G (packet ..)) = _
    rw [packet,sndPair,fstPair]
  have q : at1 fee w = x := by
    unfold at1 fee; rw [rightE,rightE,Equations.proj]; change G (G (packet ..)) = _
    rw [packet,sndPair,sndPair]
  have z : at1 (constant 0) w = Z := by unfold at1; rw [constE,lit_zero]
  constructor
  · apply Shell.fam_ok (u:=s) (a:=a) (by rw [z]; exact neg)
    apply Shell.inst_ok (u:=s) (a:=a)
    · rw [j,valAtM_cons_S,lenPR_cons]
      exact ⟨leSucc pos.1,pos.2⟩
    · rw [u]; exact Closing.param_ok ..
    rw [u]
    apply Shell.custom_ok
    dsimp only
    rw [packed,oneE,pNode1E,Equations.proj,Equations.proj,Equations.proj]
    change at2 baseOk (mk _ (at1 fee w) (node1M 16 t)) _ = O ∧ _
    rw [q,plan_mk]
    exact ⟨subtree_intro ok,q⟩
  · have meth : at1 Shell.selectPR w = selectBodyM := Rep_StockSponsor_selectBody_M _
    rw [← meth,← j,← q]
    unfold sponsor Shell.fam Shell.inst sub at1
    simp only [Shell.bill,Shell.famPrice,Shell.instPrice,pNode1E,pNode2E,constE,lit_zero,lit_one]
    rfl

#print axioms good
end Pin
end StockSponsor.PRA.Delayed
