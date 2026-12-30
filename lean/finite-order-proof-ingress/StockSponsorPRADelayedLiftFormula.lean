import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedLiftKey
import StockSponsorPRADelayedLiftTerm
import StockSponsorPRADelayedSubCases

/-!
**Search terms** · fullLiftPR | variable depth | lifted formula table index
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


open StockIndexedSourcePRNumTransform (numPR numStep src1 src2 buildNode shiftNPR substNPR substNVar shiftTmPR)


open StockIndexedSourcePRSubst (termSubPR termStep)
open StockIndexedSourcePRScope (levelPR)
open StockIndexedSourcePRTermCheck (termHasPR)
open StockModelSourceGrammar (Parsed)

open StockIndexedSourcePRSubst (fullSubPR fstep src3)

open StockIndexedSourcePRLift (numLiftVar numLiftPR tmLiftPR lstep fullLiftPR liftVectorPR seqLiftPR)

theorem liftFetch_under (s p t x : M) (j : Nat) (lo : 2 ≤ j) :
    liftFetch s (node2M j t x) (amount s p) x
      (if s = t then S (amount s p) else amount s p) = liftAt s x (amount s (consN t p)) := by
  have lt : S x <ₚ node2M j t x := by
    have gap := (fieldM_slack_M (w:=node2M j t x) (by rw [fieldM_node2_0]; exact Template.lit_le lo)).2
    rw [fieldM_node2_2] at gap
    exact gap
  rw [amount_cons,show (t = s) = (s = t) from propext eq_comm]
  apply liftFetch_lt
  split
  · have h := combinedKey_M (d:=amount s p) lt (leR O)
    rw [O,addS,addZ] at h
    exact h
  · exact pair_drop (leTrans (leStep _) lt) (leR _)

theorem liftFetch_old (s a k : M) (j : Nat) (nz : a ≠ Z) :
    liftFetch s a k (fieldM a j) k = liftAt s (fieldM a j) k :=
  liftFetch_lt _ _ _ _ _ (pair_drop (fieldM_lt_any nz _) (leR _))


set_option linter.unusedSimpArgs false

theorem lift_formula_at (a b p s u : M) (ok : Parsed .formula a) :
    render (liftAt s a (amount s p)) (nest (held s u b) p) = render a (nest b p) := by
  refine form_induct (fun x r => render (liftAt s x (amount s r)) (nest (held s u b) r) =
    render x (nest b r)) ?_ ?_ a p ok
  · unfold render nest liftAt amount foldrM F G pairN tri
    pra_matrix
  intro x r parse l m
  have nz : x ≠ Z := fun e => StockModelSourceGrammar.syntax_nonzero .formula (by decide) (e ▸ parse)
  rw [lift_step]
  cases form_case x parse <;>
    simp (config := {decide := true}) only [fieldM_node0_0,fieldM_node1_0,fieldM_node2_0,
      fieldM_node3_0,StockStackGo.lit_eq,ite_true,ite_false]
  case bot => rw [render_bottom,render_bottom]
  case eq t x y px py =>
    rw [fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,render_equal,render_equal,
      lift_term_at _ _ _ _ _ px,lift_term_at _ _ _ _ _ py]
  case mem t x y px py =>
    rw [fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,render_mem,render_mem,
      lift_term_at _ _ _ _ _ px,lift_term_at _ _ _ _ _ py]
  case neg x px =>
    rw [fieldM_node1_1] at l
    rw [liftFetch_old _ _ _ _ nz,fieldM_node1_1,render_neg,render_neg,l px]
  case imp x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [liftFetch_old _ _ _ 1 nz,liftFetch_old _ _ _ 2 nz,fieldM_node2_1,fieldM_node2_2,
        render_imp,render_imp,l px,m py]
  case conj x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [liftFetch_old _ _ _ 1 nz,liftFetch_old _ _ _ 2 nz,fieldM_node2_1,fieldM_node2_2,
        render_and,render_and,l px,m py]
  case disj x y px py =>
    rw [fieldM_node2_1] at l
    rw [fieldM_node2_2,same_path _ (by decide)] at m
    rw [liftFetch_old _ _ _ 1 nz,liftFetch_old _ _ _ 2 nz,fieldM_node2_1,fieldM_node2_2,
        render_or,render_or,l px,m py]
  case all t x px =>
    rw [fieldM_node2_2,more_path _ (by decide)] at m
    have sub := m px
    rw [nest_cons,nest_cons] at sub
    rw [fieldM_node2_1,fieldM_node2_2,liftFetch_under _ _ _ _ _ (by decide),
        render_forall,render_forall,sub]
  case ex t x px =>
    rw [fieldM_node2_2,more_path _ (by decide)] at m
    have sub := m px
    rw [nest_cons,nest_cons] at sub
    rw [fieldM_node2_1,fieldM_node2_2,liftFetch_under _ _ _ _ _ (by decide),
        render_exists,render_exists,sub]

theorem lift_formula (a b s u : M) (ok : Parsed .formula a) :
    render (at3 fullLiftPR a s Z) (held s u b) = render a b := by
  have h := lift_formula_at a b Z s u ok
  rw [amount_empty,nest_empty,nest_empty] at h
  have e : at3 fullLiftPR a s Z = liftAt s a Z := by
    unfold at3 fullLiftPR
    rw [twoE,pairE,Equations.proj,Equations.proj,Equations.proj]; rfl
  rw [e,h]

#print axioms lift_formula
end Numeric
end StockSponsor.PRA.Delayed
