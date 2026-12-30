import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedAtom

/-!
**Search terms** · witness safety | numeric descriptor | closed term | stable under shift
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


def Stable (x : M) := Safe Z x ∧ liftSlot x = x

theorem stable_name (b s i : M) (h : at1 nominalScope b = O) : Stable (readName b s i) := by
  have a := read_atom b s i h
  unfold atom at a
  rw [a]
  exact ⟨safe_p ..,lift_p ..⟩

theorem stable_zero : Stable (eZeroM : M) :=
  ⟨⟨Template.wf Z .zero,Template.close Z .zero 0 (by decide)⟩,lift_num .zero⟩

set_option linter.unusedSimpArgs false

variable {x y : M}

theorem Stable.succ (h : Stable x) : Stable (eSuccM x) := by
  refine ⟨h.1.succ,?_⟩
  rw [lift_rec _ (by rw [eSuccM,fieldM_node1_0]; exact Template.lit_le (by decide))]
  simp (config := {decide := true}) only [eSuccM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
    fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,h.2]

theorem Stable.add (h : Stable x) (k : Stable y) : Stable (eAddM x y) := by
  refine ⟨h.1.add k.1,?_⟩
  rw [lift_rec _ (by rw [eAddM,fieldM_node2_0]; exact Template.lit_le (by decide))]
  simp (config := {decide := true}) only [eAddM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
    fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,h.2,k.2]

theorem Stable.mul (h : Stable x) (k : Stable y) : Stable (eMulM x y) := by
  refine ⟨h.1.mul k.1,?_⟩
  rw [lift_rec _ (by rw [eMulM,fieldM_node2_0]; exact Template.lit_le (by decide))]
  simp (config := {decide := true}) only [eMulM,fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
    fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false,h.2,k.2]

theorem number_empty (v : PR 2) (u : M) :
    number v Z u = fieldM (at2 v Z u) 1 := by
  unfold number describePR runNum
  rw [appendAt_eq]
  let tab := at2 (tableAt (step v (code Static.Numerals.Term.zero) nextNum addNum mulNum)) Z u
  let g := push (Z : M) (push tab (push u Fin.elim0))
  have g0 : g 0 = Z := rfl
  have g2 : g 2 = u := rfl
  change fieldM (eval (step v _ nextNum addNum mulNum) g) 1 = _
  rw [step,testTag,equalEval,srcTag,oneE,oneE,Equations.proj,g0,fE,predE,predZ,fstZ,
    const_model,lit_zero,ite_eq_left rfl,twoE,srcField,fieldE,oneE,oneE,Equations.proj,
    Equations.proj,g0,g2,predE,gE,predZ,sndZ,fieldM_Z]

theorem old_name (f : Rep u l) (i x : M) :
    fieldM (at2 (oldPR f) i x) 1 = readName (at1 f.out.pr x) Z i := by
  rw [old_val,Rep.namesNat,read_eval,param_rep,item_rep,Rep.sortNat,Calc_K_M,lit_zero]

theorem stable_num (f : Rep u l) (x : M) (h : at1 nominalScope (at1 f.out.pr x) = O) :
    ∀ w, Stable (number (oldPR f) w x) := by
  apply strongQF
  · unfold Stable Safe wfEM closedEM liftSlot pairN tri number fieldM
    pra_matrix
  intro w ih
  by_cases z : w = Z
  · rw [z,number_empty,old_name]; exact stable_name _ _ _ h
  have a := ih _ (fieldM_lt_any z 1)
  have b := ih _ (fieldM_lt_any z 2)
  rw [value_rec _ _ _ z]
  rw [old_name]
  split
  · exact stable_name _ _ _ h
  split
  · exact stable_zero
  split
  · exact a.succ
  split
  · exact a.add b
  · exact a.mul b

#print axioms stable_num
end Numeric
end StockSponsor.PRA.Delayed
