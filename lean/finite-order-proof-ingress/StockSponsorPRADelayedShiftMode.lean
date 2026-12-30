import StockSponsorPRADelayedNumberOuter

/-!
**Search terms** · general shift mode | closed lift | abstraction witness

Generalize Closing.renameWord_rec and Closing.fixed to the zero mode used
by E.up. The only changed instruction is replacement on a free slot.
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

namespace ShiftMode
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

open Static (shiftStep)
open StockIndexedUnifiedPRRawPlug (plugStep)
private theorem unaryE_M (tag : Nat) (x : PR 3) (v : Fin 3 → M) :
    eval (StockIndexedUnifiedPRArithmetic.unary tag x) v = node1M tag (eval x v) := by
  unfold StockIndexedUnifiedPRArithmetic.unary
  simp only [push_model, const_model, Equations.zero]; rfl

private theorem node2E_M (tag : Nat) (x y : PR 3) (v : Fin 3 → M) :
    eval (StockIndexedUnifiedPRPaintThin.node2 tag x y) v = node2M tag (eval x v) (eval y v) := by
  unfold StockIndexedUnifiedPRPaintThin.node2 StockIndexedUnifiedPRPaintThin.vector2
  simp only [push_model, const_model, Equations.zero]; rfl


def renameWord (L d w : M) := at2 (appendAt shiftStep) (pairN w d) L

-- As in plugM_rec, every structural call reads a strictly earlier table entry.
theorem renameWord_rec (L d w : M) :
    let t := fieldM w 0
    let f1 := fieldM w 1
    let f2 := fieldM w 2
    renameWord L d w =
      if t = lit 1 then at3 Static.replacement L f1 d
      else if t = lit 3 then eSuccM (renameWord L d f1)
      else if t = lit 4 then eAddM (renameWord L d f1) (renameWord L d f2)
      else if t = lit 5 then eMulM (renameWord L d f1) (renameWord L d f2)
      else if t = lit 6 then eAbsM f1 (renameWord L (S d) f2)
      else if t = lit 8 then eEqM (renameWord L d f1) (renameWord L d f2)
      else if t = lit 9 then eApM (renameWord L d f1) (renameWord L d f2)
      else if t = lit 10 then eNegM (renameWord L d f1)
      else if t = lit 11 then eConjM (renameWord L d f1) (renameWord L d f2)
      else if t = lit 12 then eAllM f1 (renameWord L (S d) f2)
      else w := by
  intro t f1 f2
  rw [renameWord,appendAt_eq]
  let tb := at2 (tableAt shiftStep) (pairN w d) L
  let g := push (pairN w d) (push tb (push L Fin.elim0))
  have e : g 0 = pairN w d := rfl
  have z : g 2 = L := rfl
  have first : eval (one Aperture.Code.first (.proj 0)) g = w := by
    rw [oneE,Equations.proj,e,fE,fstPair]
  change eval shiftStep g = _
  by_cases c1 : t = lit 1
  · rw [ite_eq_left c1,shiftStep,matchTagHit _ _ _ _ _ (by rw [first]; exact c1),threeE,
      fieldE,first,oneE,Equations.proj,Equations.proj,e,z,gE,sndPair]
  rw [ite_eq_right c1,shiftStep,matchTagMiss _ _ _ _ _ (by rw [first]; exact c1),threeE,
    Equations.proj,Equations.proj,Equations.zero]
  change at3 plugStep (pairN w d) tb Z = _
  unfold at3 plugStep
  have hp0 : push (pairN w d) (push tb (push (Z : M) Fin.elim0)) 0 = pairN w d := rfl
  have hp1 : push (pairN w d) (push tb (push (Z : M) Fin.elim0)) 1 = tb := rfl
  simp only [pMatchIte, unaryE_M, node2E_M, pairE, incE, oneE, priorE, fieldE, Equations.proj,
    hp0, hp1, fE, gE, fstPair, sndPair]
  have h1 : ∀ (k : Nat), 2 ≤ k → fieldM w 0 = lit k →
      valAtM (pairN w d ⊖ₚ S (pairN f1 d)) tb = renameWord L d f1 ∧
      valAtM (pairN w d ⊖ₚ S (pairN f2 d)) tb = renameWord L d f2 ∧
      valAtM (pairN w d ⊖ₚ S (pairN f2 (S d))) tb = renameWord L (S d) f2 := by
    intro k hk htk
    have ⟨hs1, hs2⟩ := fieldM_slack_M (w := w) (by rw [htk]; exact Template.lit_le hk)
    have hlt1 : pairN f1 d <ₚ pairN w d := by
      have h := combinedKey_M (d := d) (e := Z) hs1 (leZ O); rwa [addZ] at h
    have hlt2 : pairN f2 d <ₚ pairN w d := by
      have h := combinedKey_M (d := d) (e := Z) hs2 (leZ O); rwa [addZ] at h
    have hlt2s : pairN f2 (S d) <ₚ pairN w d := by
      have h := combinedKey_M (d := d) (e := O) hs2 (leR O); rwa [O, addS, addZ] at h
    exact ⟨priorM_tableAtM shiftStep L hlt1,
           priorM_tableAtM shiftStep L hlt2,
           priorM_tableAtM shiftStep L hlt2s⟩
  rw [ite_eq_right c1]
  by_cases c3 : t = lit 3
  · rw [ite_eq_left c3, ite_eq_left c3, (h1 3 (by decide) c3).1]; rfl
  rw [ite_eq_right c3, ite_eq_right c3]
  by_cases c4 : t = lit 4
  · rw [ite_eq_left c4, ite_eq_left c4, (h1 4 (by decide) c4).1, (h1 4 (by decide) c4).2.1]; rfl
  rw [ite_eq_right c4, ite_eq_right c4]
  by_cases c5 : t = lit 5
  · rw [ite_eq_left c5, ite_eq_left c5, (h1 5 (by decide) c5).1, (h1 5 (by decide) c5).2.1]; rfl
  rw [ite_eq_right c5, ite_eq_right c5]
  by_cases c6 : t = lit 6
  · rw [ite_eq_left c6, ite_eq_left c6, (h1 6 (by decide) c6).2.2]; rfl
  rw [ite_eq_right c6, ite_eq_right c6]
  by_cases c8 : t = lit 8
  · rw [ite_eq_left c8, ite_eq_left c8, (h1 8 (by decide) c8).1, (h1 8 (by decide) c8).2.1]; rfl
  rw [ite_eq_right c8, ite_eq_right c8]
  by_cases c9 : t = lit 9
  · rw [ite_eq_left c9, ite_eq_left c9, (h1 9 (by decide) c9).1, (h1 9 (by decide) c9).2.1]; rfl
  rw [ite_eq_right c9, ite_eq_right c9]
  by_cases c10 : t = lit 10
  · rw [ite_eq_left c10, ite_eq_left c10, (h1 10 (by decide) c10).1]; rfl
  rw [ite_eq_right c10, ite_eq_right c10]
  by_cases c11 : t = lit 11
  · rw [ite_eq_left c11, ite_eq_left c11, (h1 11 (by decide) c11).1, (h1 11 (by decide) c11).2.1]; rfl
  rw [ite_eq_right c11, ite_eq_right c11]
  by_cases c12 : t = lit 12
  · rw [ite_eq_left c12, ite_eq_left c12, (h1 12 (by decide) c12).2.2]; rfl
  rw [ite_eq_right c12, ite_eq_right c12]

#print axioms renameWord_rec
end ShiftMode
end StockSponsor.PRA.Delayed
