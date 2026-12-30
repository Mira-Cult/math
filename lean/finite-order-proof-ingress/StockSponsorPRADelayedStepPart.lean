import StockSponsorPRADelayedCapWords

/-!
**Search terms** · stepPart | ground tester | universal successor transition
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

namespace Linked
open Static (Rep)
open RichGentzen (E Tree Br)
open Closing (proof shut Form fixed guard_shape)
open Numeric (held)
open Aperture.Code (left right constant)
open StockD4CodeHeader (mkPR packed)
open PortPeel (peel)
set_option maxHeartbeats 600000

open Static (Task Calc Clause Branch binary)
open Numeric (runNum no_calls)
open StockLogicalInput23 (GuardKey)
open StockModelEmptyGuardRoster (binary_m)
open Z3Source (Tm NumTm)
variable {X : Type} {u : X → Nat}

open StockD4OldRootSigned (rootG c_eval)
open StockWordFields (nth)
open Witness (frameAt tagOf)
open Roster (Visible roster guard_hit)
open Numeric (guard term readName)
open Static.Occurrence (inputWord)
open StockIndexedUnifiedPRTableAt (three)
open Aperture.Code (add pred)

variable {ctx : X → Z3Source.Ctx} {tm : X → Tm} {m : X → Nat} {a : X → E} {C : X → Br}

variable {l : X → Static.Scope}
open StockModelSourceGrammar (Parsed)
open StockIndexedSourcePRTermCheck (termHasPR)
open Aperture.Code (chooseZero)

open StockIndexedUnifiedPRScaffold (lookupPR dropPR)
open StockModelOrderedCat (size len_map)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockScopedLinkedNumber (Basis Layout)
open RichGentzen (Names Line)
open Numeric (readName)

open Static (closeBound tick period)
open Static.Numerals (Term clauses)
variable {t : X → Term} {w : X → E}
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

open Aperture.Code (eqIf)
open StockIndexedUnifiedPRTable (priorPR appendPR tablePR)
open StockLegacyInitGate (equalEval)

open Static.Numerals (Gauge)
open NumberRank (runc plus mul carry)

open Static.Numerals
open NumberLocal (box_cast Rep_answer_M historical)

open NumberLocal (kind_eval starts runs steps)
open Closing (input_fst answer_val not_empty)
open StockRawAppend (app)
open Static (Piece)

open NumberLocal (opcode)

open Closing (inside check_clash check_offer check_deny check_affirm check_inst check_split)
open Numeric (Stable slot)

open Static (Cap)

open Numeric (liftSlot lift_p slot_self plug_p plug_ap plug_arr plug_succ)

def raw (w : M) := arrM (eApM (liftSlot w) (slot 0)) (eApM (liftSlot w) (eSuccM (slot 0)))
def stepPart (w a D : M) :=
  let x := eApM w a
  let y := eApM w (eSuccM a)
  let l := trClashM w a
  pairN (consN (node3M 4 Z (raw w) a) (consN (node1M 0 (eConjM x (eNegM y)))
    (consN (node3M 3 x (eNegM y) l) (consN (node1M 1 y) Z))))
    (rightT x y (consN (sPosM (arrM x y)) D))

theorem stepPart_eval (p : Rep u w) (q : Rep u a) (z : Rep u C) (x : M) :
    at1 (p.Numerals_stepPart q z).out.pr x =
      stepPart (at1 p.out.pr x) (at1 q.out.pr x) (at1 z.out.pr x) := by
  let i := (Rep.K (u:=u) 0).E_slot
  let v := (Rep.K 0).E_up p
  let h := (v.E_ap i).E_arr (v.E_ap i.E_succ)
  let A := p.E_ap q
  let B := p.E_ap q.E_succ
  let l := p.Tree_clash q
  let s := ((Rep.K 0).Cap_allT h q).cons ((A.E_conj B.E_neg).Cap_notT.cons
    ((A.Cap_andF B.E_neg l).cons (B.Cap_notF.cons Rep.nil)))
  change at1 (s.pair (A.StockPALeavesSymbolicSix_rightT B ((A.E_arr B).Signed_pos.cons z))).out.pr x = _
  unfold s h i v A B l
  simp only [Rep_pair_M,rightT_eval,Rep_cons_M,cap_allT,cap_notT,cap_andF,cap_notF,Rep_nil_M,
    Rep_Signed_pos_M,Closing.Tree_clash_val,arr_rep,Rep_E_conj_M,Rep_E_neg_M,Rep_E_ap_M,
    Rep_E_succ_M,Numeric.up_eval,Numeric.slot_eval,Rep_K_M]
  rfl

theorem step_open (n a : M) :
    let w := ePM O n
    plugM a Z (raw w) = arrM (eApM w a) (eApM w (eSuccM a)) := by
  intro w
  unfold raw w
  rw [lift_p,plug_arr,plug_ap,plug_ap,plug_succ,plug_p]
  erw [slot_self _ 0]

theorem step_ok (n a D T : M) (ok : Stable a)
    (main : memM (sPosM (step (ePM O n))) D = O)
    (arg : memM (sPosM (eApM (ePM O n) a)) D = O) :
    Delivers D (eApM (ePM O n) (eSuccM a)) (stepPart (ePM O n) a D) T := by
  dsimp only [Delivers,stepPart]
  rw [sndPair,complete_pair]
  refine ⟨(((keeps_push _ _).push _).push _).push _,inside ..,?_⟩
  intro good
  simp only [apply_cons,apply_nil,wrap_allT,wrap_notT,wrap_andF,wrap_notF]
  apply check_inst main ((termOkM_iff ..).mpr ok.1)
  change treeCheckM _ (consN (sPosM (plugM a Z (raw (ePM O n)))) D) = O
  rw [step_open]
  apply use_imp (inside ..) _ good
  exact check_clash (memM_cons_tail (memM_cons_tail (memM_cons_tail arg))) (inside ..)

#print axioms stepPart_eval
#print axioms step_ok
end Linked
end StockSponsor.PRA.Delayed
