import StockSponsorPRADelayedJobHeight
import StockSponsorPRADelayedNumberRank
import StockSponsorPRADelayedNumberZeroKeys

/-!
**Search terms** · field mass | numerical job schedule | recursive word rank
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

theorem five_eq (x : M) : five x = NumberRank.five x := by
  unfold NumberRank.five five
  rw [Eigen.five_steps]
  simp only [timesM_S_left,timesM_Z_left,addZ,addAssoc]

theorem work_rank (t p D : M) : at1 height (work t p D) = runc (load p) t := by
  rw [rank_work,runc,five_eq,two_steps,addS,addS,addZ]

theorem load_plus (p : M) (h : fieldM p 0 = lit 1) :
    load p = plus (load (fieldM p 4)) (fieldM p 3) := by
  rw [load_eq,h,ite_eq_right (lit_ne (by decide)),ite_eq_left rfl,
    plus,five_eq,three_steps,addS,addS,addS,addZ]

theorem load_mul (p : M) (h : fieldM p 0 = lit 2) :
    load p = mul (load (fieldM p 4)) (fieldM p 3) := by
  rw [load_eq,h,ite_eq_right (lit_ne (by decide)),ite_eq_right (lit_ne (by decide)),ite_eq_left rfl,
    mul,five_eq,four_steps,addS,addS,addS,addS,addZ]

theorem load_carry (p : M) (h : fieldM p 0 = lit 3) :
    load p = carry (load (fieldM p 4)) := by
  rw [load_eq,h,ite_eq_right (lit_ne (by decide)),ite_eq_right (lit_ne (by decide)),
    ite_eq_right (lit_ne (by decide))]; rfl

theorem mass (t : M) (nz : t ≠ Z) : S (fieldM t 2 ⊕ₚ fieldM t 3) ≤ₚ t := by
  have h := StockPairRaw.mass_strict 4 t nz
  change S (Aperture.PRA.head t ⊕ₚ (Aperture.PRA.head (tail t) ⊕ₚ
      (Aperture.PRA.head (tail (tail t)) ⊕ₚ (Aperture.PRA.head (tail (tail (tail t))) ⊕ₚ Z)))) ≤ₚ t at h
  rw [addZ] at h
  rw [Template.field_nth,Template.field_nth]
  exact leTrans (leSucc (leTrans (leParts' _ _) (leParts' _ _))) h

theorem mono {x y : M} (p : M) (h : x ≤ₚ y) : runc p x ≤ₚ runc p y :=
  add_le_add_M (add_le_add_M (leR _) (timesM_mono_right _ h)) (leR _)

theorem below_add (t p : M) (nz : t ≠ Z) :
    runc (plus p (fieldM t 2)) (fieldM t 3) <ₚ runc p t :=
  leTrans (NumberRank.run_add ..) (mono _ (mass t nz))

theorem below_mul (t p : M) (nz : t ≠ Z) :
    runc (mul p (fieldM t 2)) (fieldM t 3) <ₚ runc p t :=
  leTrans (NumberRank.run_mul ..) (mono _ (mass t nz))

theorem below_succ (t p : M) (nz : t ≠ Z) :
    runc p (fieldM t 2) <ₚ runc p t :=
  leTrans (NumberRank.run_succ ..) (mono _ (fieldM_lt_any nz 2))

#print axioms below_add
#print axioms below_mul
#print axioms below_succ
#print axioms work_rank
end Linked
end StockSponsor.PRA.Delayed
