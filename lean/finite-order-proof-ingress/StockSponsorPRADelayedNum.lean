import StockSponsorPRADelayedPAInfer

/-!
**Search terms** · arbitrary model NumFold | primitive recursion | coded term value equations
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

def runNum (v : PR 2) (z : Nat) (s : PR 1) (a m : PR 2) :=
  appendAt (step v z s a m)

theorem arg {k : Nat} (w : PR k) (j : Nat) (g : Fin k → M) (live : eval w g ≠ Z) :
    eval (srcField w j) g = fieldM (eval w g) (j+1) := by
  rw [srcField,fieldE,oneE,oneE,gE,predE]
  rw [← cons_eta _ live,fieldM_cons_succ,consN,predS,sndPair]

theorem step_eq (v : PR 2) (z : Nat) (s : PR 1) (a m : PR 2) (w u : M) (nz : w ≠ Z) :
    let f := runNum v z s a m
    let t := fieldM w 0
    let x := fieldM w 1
    let y := fieldM w 2
    let l := at2 f x u
    let r := at2 f y u
    at2 f w u =
      if t = lit 0 then at2 v x u else if t = lit 1 then lit z
      else if t = lit 2 then at1 s l else if t = lit 3 then at2 a l r else at2 m l r := by
  intro f t x y l r
  let tab := at2 (tableAt (step v z s a m)) w u
  let g := push w (push tab (push u Fin.elim0))
  have g0 : g 0 = w := rfl
  have g1 : g 1 = tab := rfl
  have g2 : g 2 = u := rfl
  have tag : eval (srcTag (.proj 0)) g = t := by
    erw [StockD4LeafInfer.tag_eval,Equations.proj,g0,StockD4SourceHeight.tag_head w nz]
    exact (Template.field_nth w 0).symm
  have read (i : Nat) : eval (srcField (.proj 0) i) g = fieldM w (i+1) := by
    rw [arg _ _ _ (by rw [Equations.proj,g0]; exact nz),Equations.proj,g0]
  have prior (i : Nat) : valAtM (w ⊖ₚ S (fieldM w i)) tab = at2 f (fieldM w i) u :=
    priorM_tableAtM _ _ (fieldM_lt_any nz _)
  unfold f runNum
  rw [appendAt_eq]
  change eval (step v z s a m) g = _
  unfold step
  simp only [testTag,equalEval,tag,const_model,constE,twoE,oneE,priorE,read,Equations.proj,g0,g1,g2,prior]
  rfl

#print axioms step_eq
end Numeric
end StockSponsor.PRA.Delayed
