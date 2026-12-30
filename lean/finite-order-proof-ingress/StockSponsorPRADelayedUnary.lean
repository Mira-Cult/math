import StockSponsorPRADelayedCut

/-!
**Search terms** · unary child | original compiler return | rerooted source inference | exact mapper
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
open StockWordFields (nth)
open StockModelCompilerArm (same unarySlot oldCtx oldScope)
open StockModelCompilerOne (rawEntry rawTurn unaryTag)
open StockModelOriginalCutSelect (cutTable)
open StockModelCutFirstCall (src)
open StockD4InferChildEquation (childTable)
open StockSponsor.Static (planPR)
open StockSponsor.Static.Rules (opcode)
open Aperture.Code (left right)

def finishOne (bill : PR 1) := one bill (pair (right src) (left src))

def UnaryBill (j : Nat) (bill : PR 1) : Prop :=
  ∃ d, cutTable[j]? = some d ∧ d.entry = rawEntry (same (unarySlot j)) ∧
    d.turn = rawTurn (same (unarySlot j)) (finishOne bill)

theorem unary (j : Nat) (bill : PR 1) (bytes : UnaryBill j bill)
    (old : j ≠ 20 ∧ j ≠ 22) (p c b l : M) (parse : Parsed .proof p)
    (tag : Aperture.PRA.head p = lit j)
    (prev : previous baseOk (pairN p (pairN c b)) Z l) :
    let w := pairN p (pairN c b)
    let x := pairN (nth p (unarySlot j)) (pairN c b)
    wanted baseOk x l ∧ at3 childTable p c Z = at1 inferAt.out.pr x ∧
    at1 planPR w = at1 bill (pairN (pairN (at1 inferAt.out.pr x) (plan l)) w) := by
  intro w x
  obtain ⟨d,sel,st,turn⟩ := bytes
  let k := same (unarySlot j)
  have op : at1 opcode w = lit j := (StockModelCompilerZero.opcode p c b).trans tag
  have ask := (StockModelCompilerAtlas.arityOne w j d op sel k (finishOne bill) st turn).1
  have addr : at1 k w = x := StockModelCompilerArm.same_value _ _ _ _
  rw [addr] at ask
  have child := fetched prev ask
  have non : Aperture.PRA.head p ≠ lit 20 ∧ Aperture.PRA.head p ≠ lit 22 := by
    rw [tag]; exact ⟨lit_ne old.1,lit_ne old.2⟩
  obtain ⟨_,_,_,_,_,e,parsed,state⟩ := StockD4SourceAsked.deck p c b Z x parse non (.inl rfl) ask
  have ok : Parsed .proof (Aperture.PRA.F x) := by rw [e,fstPair]; exact parsed
  have inf : at3 childTable p c Z = at1 inferAt.out.pr x := by
    rw [StockD4InferChildEquation.child_eval,state,condS,predS,fstPair,sndPair,e,
      StockModelCutRootSequent.infer_model]
    rfl
  refine ⟨child,inf,?_⟩
  have earlier := StockModelCompilerArm.earlier _ (StockModelCompilerMenu.positiveUnary j)
    oldCtx oldScope p c b parse
  have done := StockModelCompilerTotal.exact x ok
  have low : Aperture.PRA.F (StockModelCompilerChild.fetched (at1 k w)) = Z := by rw [addr]; exact done
  have proof := StockModelCompilerOne.result_from w j op d sel k (finishOne bill) st turn earlier low
  rw [StockModelOriginalCompiler.exact]
  change G (StockModelCompilerChild.fetched w) = _
  rw [proof,sndPair,StockModelCutExactChildPlan.response,addr,← child.2]
  generalize pairN (at1 inferAt.out.pr x) (plan l) = v
  unfold finishOne left right src at1
  have ve : push (pairN w v) Fin.elim0 0 = pairN w v := rfl
  rw [oneE,pairE,oneE,oneE,Equations.proj,ve,fE,gE,fstPair,sndPair]
  rfl

#print axioms unary
end StockSponsor.PRA.Delayed
