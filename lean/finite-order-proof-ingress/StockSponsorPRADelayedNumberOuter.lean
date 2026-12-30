import StockSponsorPRADelayedNumericCode

/-!
**Search terms** · Number outer shell | universal tester | body reduction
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

open Numeric (slot slot_self slot_unchanged liftSlot lift_slot lift_p plug_arr plug_conj plug_ap
  plug_zero plug_succ plug_all plug_eq Stable isNat)
open Closing (inside check_fresh check_affirm check_split check_deny bound_ok)

theorem slot_rise (i : Nat) : liftSlot (slot i : M) = slot (i+1) := by
  rw [slot,lift_slot]; rfl

theorem outer (x : M) : isNat x = eAllM O (testBody x) := by
  unfold testBody base inv ind step
  rw [slot_rise,slot_rise]; rfl

theorem open_test (x n : M) (stable : Stable x) :
    let w := ePM O n
    plugM w Z (testBody x) = arrM (base w) (eApM w x) := by
  intro w
  unfold testBody base inv ind step w
  rw [slot_rise,slot_rise,lift_p,lift_p,stable.2]
  simp only [plug_arr,plug_conj,plug_ap,plug_all,plug_zero,plug_eq,plug_succ,stable.1.plug]
  erw [slot_self _ 2,slot_self _ 1,slot_self _ 0,slot_unchanged _ 1 2 (by decide),
    slot_unchanged _ 0 2 (by decide),slot_unchanged _ 0 1 (by decide)]

theorem right_ok (a b D t : M) (mem : memM (sNegM (arrM a b)) D = O)
    (ok : treeCheckM t (rightF a b D) = O) : treeCheckM (impF a b t) D = O := by
  apply check_affirm mem
  apply check_split (inside ..)
  apply check_deny (memM_cons_tail (inside ..))
  exact ok

theorem tree_ok (t D : M)
    (mem : memM (sNegM (isNat (fieldM t 1))) D = O)
    (stable : Stable (fieldM t 1))
    (ok : let w := ePM O (brRoofM D)
          treeCheckM (body t w (context w (fieldM t 1) D)) (context w (fieldM t 1) D) = O) :
    treeCheckM (tree t D) D = O := by
  rw [outer] at mem
  apply check_fresh mem (bound_ok mem)
  rw [open_test _ _ stable]
  apply right_ok _ _ _ _ (inside ..)
  apply check_split (memM_cons_tail (inside ..))
  apply check_split (memM_cons_tail (inside ..))
  exact ok

theorem read_value (b : M) : ∀ w, fieldM (at2 descriptor w b) 1 = Numeric.numeral b w := by
  apply strongQF
  · unfold Numeric.numeral Numeric.number fieldM; pra_matrix
  intro w ih
  by_cases z : w = Z
  · rw [z,Numeric.num_empty,descriptor,empty,variable_val,fieldM_node3_1]
  have l := ih _ (fieldM_lt_any z 1)
  have r := ih _ (fieldM_lt_any z 2)
  change Numeric.number variablePR w b = _
  rw [Numeric.value_rec _ _ _ z,variable_val,fieldM_node3_1,Numeric.num_step _ _ z]
  change Numeric.number variablePR _ _ = _ at l r
  rw [l,r]

def BodyCheck (M : Type) [Ops M] [Model M] : Prop :=
  ∀ (ex : Bool) (p c b : M), Source (tagOf ex) p c b →
    nth p 1 = Z → fieldM (nth p 3) 0 = lit 0 → Parsed .numeral (fieldM (nth p 3) 1) →
    fieldM (fieldM (nth p 3) 1) 0 ≠ lit 0 →
    let D := frameAt ex p c b
    let t := at2 descriptor (fieldM (nth p 3) 1) b
    let w := ePM O (brRoofM D)
    let F := context w (fieldM t 1) D
    treeCheckM (body t w F) F = O

theorem number_check (ok : BodyCheck M) : NumberCheck M := by
  intro ex p c b h sort tag num ne D
  have v := Numeric.term_numeric (nth p 3) b tag
  have stable := Numeric.stable_term _ _ (Witness.operands ex p h.1 h.2.1).2 h.2.2.2.2
  apply tree_ok
  · rw [read_value,← v]
    dsimp only [D,frameAt]
    rw [sort,Numeric.guard,condZ]
    exact inside ..
  · rw [read_value,← v]
    exact stable
  exact ok ex p c b h sort tag num ne

#print axioms read_value
#print axioms number_check
#print axioms tree_ok
end Linked
end StockSponsor.PRA.Delayed
