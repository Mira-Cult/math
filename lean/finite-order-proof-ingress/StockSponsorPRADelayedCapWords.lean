import StockSponsorPRADelayedDeliver

/-!
**Search terms** · Cap constructors | compiled rightT | concrete signed formulas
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

theorem cap_notT {a0 : X → E}
    (p0 : Rep u a0) (x : M) :
    at1 (Rep.Cap_notT p0).out.pr x =
      node1M 0 (at1 p0.out.pr x) :=
  args1_M 0 p0.out x

theorem cap_notF {a0 : X → E}
    (p0 : Rep u a0) (x : M) :
    at1 (Rep.Cap_notF p0).out.pr x =
      node1M 1 (at1 p0.out.pr x) :=
  args1_M 1 p0.out x

theorem cap_andT {a0 : X → E} {a1 : X → E}
    (p0 : Rep u a0) (p1 : Rep u a1) (x : M) :
    at1 (Rep.Cap_andT p0 p1).out.pr x =
      node2M 2 (at1 p0.out.pr x) (at1 p1.out.pr x) :=
  args2_M 2 p0.out p1.out x

theorem cap_andF {a0 : X → E} {a1 : X → E} {a2 : X → Tree}
    (p0 : Rep u a0) (p1 : Rep u a1) (p2 : Rep u a2) (x : M) :
    at1 (Rep.Cap_andF p0 p1 p2).out.pr x =
      node3M 3 (at1 p0.out.pr x) (at1 p1.out.pr x) (at1 p2.out.pr x) :=
  args3_M 3 p0.out p1.out p2.out x

theorem cap_allT {a0 : X → Nat} {a1 : X → E} {a2 : X → E}
    (p0 : Rep u a0) (p1 : Rep u a1) (p2 : Rep u a2) (x : M) :
    at1 (Rep.Cap_allT p0 p1 p2).out.pr x =
      node3M 4 (at1 p0.out.pr x) (at1 p1.out.pr x) (at1 p2.out.pr x) :=
  args3_M 4 p0.out p1.out p2.out x

theorem cap_fresh {a0 : X → Nat} {a1 : X → E} {a2 : X → Nat}
    (p0 : Rep u a0) (p1 : Rep u a1) (p2 : Rep u a2) (x : M) :
    at1 (Rep.Cap_fresh p0 p1 p2).out.pr x =
      node3M 5 (at1 p0.out.pr x) (at1 p1.out.pr x) (at1 p2.out.pr x) :=
  args3_M 5 p0.out p1.out p2.out x

theorem cap_betaT {a0 : X → Nat} {a1 : X → E} {a2 : X → E}
    (p0 : Rep u a0) (p1 : Rep u a1) (p2 : Rep u a2) (x : M) :
    at1 (Rep.Cap_betaT p0 p1 p2).out.pr x =
      node3M 6 (at1 p0.out.pr x) (at1 p1.out.pr x) (at1 p2.out.pr x) :=
  args3_M 6 p0.out p1.out p2.out x

theorem cap_betaF {a0 : X → Nat} {a1 : X → E} {a2 : X → E}
    (p0 : Rep u a0) (p1 : Rep u a1) (p2 : Rep u a2) (x : M) :
    at1 (Rep.Cap_betaF p0 p1 p2).out.pr x =
      node3M 7 (at1 p0.out.pr x) (at1 p1.out.pr x) (at1 p2.out.pr x) :=
  args3_M 7 p0.out p1.out p2.out x

theorem rightT_eval (p : Rep u a) (q : Rep u w) (z : Rep u C) (x : M) :
    at1 (p.StockPALeavesSymbolicSix_rightT q z).out.pr x =
      rightT (at1 p.out.pr x) (at1 q.out.pr x) (at1 z.out.pr x) := by
  change at1 (q.Signed_pos.cons (q.E_neg.Signed_neg.cons
    ((p.E_conj q.E_neg).Signed_neg.cons z))).out.pr x = _
  simp only [Rep_cons_M,Rep_Signed_pos_M,Rep_Signed_neg_M,Rep_E_neg_M,Rep_E_conj_M]
  rfl

#print axioms rightT_eval
end Linked
end StockSponsor.PRA.Delayed
