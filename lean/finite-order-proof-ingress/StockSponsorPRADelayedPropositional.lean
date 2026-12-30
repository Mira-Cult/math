import StockSponsorPRADelayedBinaryRows

/-!
**Search terms** · propositional dispatcher | ordered source | compiler cutover at quantifiers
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

open StockModelSourceGrammar (Parsed cannot_zero)
open StockIndexedUnifiedPRPaintThin (constant)
open StockLegacyInitGate (equalEval)
open Aperture.Code (ltIf eqIf)
open Aperture.PRA.Object (Derives plain)


def propositional := branchAt 10 (unaryEmit 9 negLS)
  (branchAt 11 (unaryEmit 10 negRS)
  (branchAt 12 (binaryEmit impLS)
  (branchAt 13 (unaryEmit 12 impRS)
  (branchAt 14 (unaryEmit 13 (andLS 0))
  (branchAt 15 (unaryEmit 14 (andLS 1))
  (branchAt 16 (binaryEmit andRS)
  (branchAt 17 (binaryEmit orLS)
  (branchAt 18 (unaryEmit 17 (orRS 0))
  (unaryEmit 18 (orRS 1))))))))))

theorem logical (j : Nat) (lo : 9 ≤ j) (hi : j < 19) : Row (M:=M) j propositional := by
  apply combine
  · intro h; have eq : j = 9 := by omega
    subst j; exact negLeft
  intro ge0
  apply combine
  · intro h; have eq : j = 10 := by omega
    subst j; exact row10
  intro ge1
  apply combine
  · intro h; have eq : j = 11 := by omega
    subst j; exact row11
  intro ge2
  apply combine
  · intro h; have eq : j = 12 := by omega
    subst j; exact row12
  intro ge3
  apply combine
  · intro h; have eq : j = 13 := by omega
    subst j; exact row13
  intro ge4
  apply combine
  · intro h; have eq : j = 14 := by omega
    subst j; exact row14
  intro ge5
  apply combine
  · intro h; have eq : j = 15 := by omega
    subst j; exact row15
  intro ge6
  apply combine
  · intro h; have eq : j = 16 := by omega
    subst j; exact row16
  intro ge7
  apply combine
  · intro h; have eq : j = 17 := by omega
    subst j; exact row17
  intro ge8
  have eq : j = 18 := by omega
  subst j; exact row18

def firstNineteen := branchAt 9 firstNine propositional

theorem propositionalRows (j : Nat) (h : j < 19) : Row (M:=M) j firstNineteen :=
  combine 9 j _ _ (covered j) (fun ge => logical j ge h)

theorem afterPropositional (rest : PR 3)
    (remaining : ∀ (N : Type) [Ops N] [Model N], ∀ j : Nat, 19 ≤ j → j < 29 → Row (M:=N) j rest) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix := by
  apply both (branchAt 19 firstNineteen rest)
  intro N _ _
  apply assemble
  intro j hj
  exact combine 19 j _ _ (propositionalRows j) (fun ge => remaining N j ge hj)

#print axioms propositionalRows
#print axioms afterPropositional
end StockSponsor.PRA.Delayed
