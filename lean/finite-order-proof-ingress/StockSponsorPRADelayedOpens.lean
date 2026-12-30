import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedInside

/-!
**Search terms** · sorted substitution | shifted occurrence | plug at three depths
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

namespace Numeric
open Static (Rep)
open Static.NumFold (step)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockIndexedSourcePRScope (srcTag srcField testTag)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockModelEmptyGuardRoster (binary_m)


open RichGentzen (E)
open Static (Pack)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockIndexedUnifiedPRScaffold (lookupPR)
open StockRawAppend (app app_cons app_zero)
open Aperture.Code (eqIf left right constant)

variable {X : Type} {u : X → Nat} {l : X → Static.Scope} {s : X → Z3Source.SortTy}

open Static (Task Calc Clause Branch)
open Template (numWord tmWord shift)
open Z3Source (NumTm Tm)

open Static.EqProgram (equation Data zero higher)
open Static (code)
open StockD4BotRender (menu)
open StockD4OldRootSigned (FmPR)



open StockD4NominalSourceLegal (nominalScope)


/-- Equality rendering inspects its operands under up to two new binders. -/
def Opens (v d x y : M) :=
  plugM v d x = y ∧ plugM v (S d) (liftSlot x) = liftSlot y ∧
    plugM v (S (S d)) (liftTwice x) = liftTwice y

theorem opens_atom (v d x s : M) (h : atom s x) : Opens v d x x := by
  unfold atom at h
  rw [h]
  unfold Opens liftTwice
  simp only [lift_p,plug_p,and_self]

theorem opens_slot (v d i : M) (lt : i <ₚ d) :
    Opens v d (node1M 1 i) (node1M 1 i) := by
  have ne : i ≠ d := fun eq => notLT _ (eq ▸ lt : d <ₚ d)
  have n1 : S i ≠ S d := fun e => ne (Equations.inj _ _ e)
  have n2 : S (S i) ≠ S (S d) := fun e => n1 (Equations.inj _ _ e)
  unfold Opens liftTwice
  simp only [lift_slot,plug_slot,ite_eq_right ne,ite_eq_right n1,ite_eq_right n2,and_self]

theorem opens_hit (v d : M) (fixed : liftSlot v = v) : Opens v d (node1M 1 d) v := by
  unfold Opens liftTwice
  simp only [lift_slot,plug_slot,ite_true,fixed,and_self]

theorem raised_name (b t i d : M) (h : at1 nominalScope b = O) :
    raiseBy d (readName b t i) = readName b t i :=
  raise_fixed _ _ (stable_name _ _ _ h).2

theorem over (k i : M) (le : k ≤ₚ i) : ∃ j, i = j ⊕ₚ k :=
  ⟨i ⊖ₚ k,by rw [addComm,invSub _ _ le]⟩

noncomputable def replaceName (v b path t i : M) :=
  let k := amount t path
  if i = k then v else
    cond (i ⊖ₚ k) (readName (nest b path) t i) (readName (nest b path) t (Aperture.PRA.P i))

theorem opens_below (v a b path t i : M) (lt : i <ₚ amount t path) :
    Opens v (depth path) (readName (nest a path) t i) (readName (nest b path) t i) := by
  obtain ⟨eq,e,k⟩ := inside a b t path i lt
  rw [← eq,e]
  exact opens_slot _ _ _ k

theorem opens_other (v b path s t i : M) (h : at1 nominalScope b = O) (ne : s ≠ t) :
    Opens v (depth path) (readName (nest (bindScope s b) path) t i)
      (readName (nest b path) t i) := by
  rcases leOrLt (amount t path) i with le|lt
  · obtain ⟨j,rfl⟩ := over _ _ le
    rw [outer,outer,bind_ne _ _ _ _ ne,(stable_name b t j h).2,raised_name _ _ _ _ h]
    exact opens_atom _ _ _ t (read_atom _ _ _ h)
  · exact opens_below _ _ _ _ _ _ lt

theorem opens_same (v b path s i : M) (h : at1 nominalScope b = O) (fixed : liftSlot v = v) :
    Opens v (depth path) (readName (nest (bindScope s b) path) s i)
      (replaceName v b path s i) := by
  dsimp only [replaceName]
  by_cases hit : i = amount s path
  · rw [ite_eq_left hit,hit]
    have at0 := outer s Z (bindScope s b) path
    rw [addZero,bind_zero,raise_slot] at at0
    rw [at0]
    exact opens_hit _ _ fixed
  rw [ite_eq_right hit]
  rcases leOrLt i (amount s path) with le|lt
  · rw [show i ⊖ₚ amount s path = Z from le,condZ]
    apply opens_below
    rcases leOrLt (S i) (amount s path) with q|q
    · exact q
    · have e := invSub i _ le
      rw [show amount s path ⊖ₚ i = Z from lePred q,addZ] at e
      exact False.elim (hit e)
  · rw [ltDiff lt,condS]
    obtain ⟨j,e⟩ := over _ _ lt
    rw [addS,← addSucc] at e
    rw [e,outer,bind_succ,addSucc,predS,outer,(stable_name b s j h).2,raised_name _ _ _ _ h]
    exact opens_atom _ _ _ s (read_atom _ _ _ h)

#print axioms opens_same
#print axioms opens_other
end Numeric
end StockSponsor.PRA.Delayed
