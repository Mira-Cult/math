import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedNumWalk

/-!
**Search terms** · structural numeral transport | arbitrary model term substitution | shiftNPR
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


set_option linter.unusedSimpArgs false

theorem num_var (b i : M) : numeral b (node1M 0 i) = readName b Z i := by
  rw [num_step _ (node1M 0 i) (Equations.nz _),fieldM_node1_0,fieldM_node1_1,ite_eq_left rfl]

theorem num_succ (b x : M) :
    numeral b (node1M 2 x) = eSuccM (numeral b x) := by
  rw [num_step _ (node1M 2 x) (Equations.nz _)]
  simp (config := {decide := true}) only [fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
    fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem num_add (b x y : M) :
    numeral b (node2M 3 x y) = eAddM (numeral b x) (numeral b y) := by
  rw [num_step _ (node2M 3 x y) (Equations.nz _)]
  simp (config := {decide := true}) only [fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
    fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

theorem num_mul (b x y : M) :
    numeral b (node2M 4 x y) = eMulM (numeral b x) (numeral b y) := by
  rw [num_step _ (node2M 4 x y) (Equations.nz _)]
  simp (config := {decide := true}) only [fieldM_node1_0,fieldM_node1_1,fieldM_node2_0,
    fieldM_node2_1,fieldM_node2_2,StockStackGo.lit_eq,ite_true,ite_false]

structure NumRel (R : M → M → Prop) : Prop where
  qf : ∀ a b, Term a → Term b → QF (fun x => R (a x) (b x))
  zero : R eZeroM eZeroM
  succ : ∀ {x y}, R x y → R (eSuccM x) (eSuccM y)
  add : ∀ {x y a b}, R x y → R a b → R (eAddM x a) (eAddM y b)
  mul : ∀ {x y a b}, R x y → R a b → R (eMulM x a) (eMulM y b)

omit [Model M] in
theorem numEq : NumRel (fun a b : M => a = b) :=
  ⟨fun _ _ => QF.eq,rfl,fun h => congrArg _ h,fun h k => by rw [h,k],fun h k => by rw [h,k]⟩

theorem numOpens (v d : M) : NumRel (Opens v d) := by
  refine ⟨?_,opens_zero ..,Opens.succ,Opens.add,Opens.mul⟩
  intro a b ha hb
  obtain ⟨f,e,hf⟩ := packTerm ha
  obtain ⟨g,u,hg⟩ := packTerm hb
  rw [show a = fun x => at2 f x e from (funext hf).symm,
      show b = fun x => at2 g x u from (funext hg).symm]
  unfold Opens liftTwice liftSlot plugM pairN tri
  pra_matrix

theorem transport_num {R : M → M → Prop} (rel : NumRel R) (a b : M)
    (op : Option (PR 2 × M))
    (vars : ∀ i, R (readName a Z i) (match op with
      | none => readName b Z i
      | some (f,c) => numeral b (at2 f i c))) :
    ∀ w, R (numeral a w) (numeral b (match op with
      | none => w
      | some (f,c) => at2 (numPR f) w c)) := by
  apply strongQF
  · refine rel.qf _ _ ?_ ?_
    · unfold numeral number fieldM; pra_matrix
    · cases op with
      | none => unfold numeral number fieldM; pra_matrix
      | some z => cases z; unfold numeral number fieldM; pra_matrix
  intro w ih
  by_cases z : w = Z
  · subst w
    cases op with
    | none => rw [num_empty,num_empty]; exact vars Z
    | some z =>
      obtain ⟨f,c⟩ := z
      dsimp only
      rw [num_empty,walk_zero]
      exact vars Z
  have l := ih _ (fieldM_lt_any z 1)
  have r := ih _ (fieldM_lt_any z 2)
  rw [num_step _ _ z]
  cases op with
  | none =>
    change R _ (numeral b w)
    rw [num_step _ _ z]
    split
    · exact vars _
    split
    · exact rel.zero
    split
    · exact rel.succ l
    split
    · exact rel.add l r
    · exact rel.mul l r
  | some z' =>
    obtain ⟨f,c⟩ := z'
    change R _ (numeral b (at2 (numPR f) w c))
    rw [walk_step _ _ _ z]
    split
    · exact vars _
    split
    · rename_i n e
      rw [num_step _ _ z,ite_eq_right n,ite_eq_left e]; exact rel.zero
    split
    · rw [num_succ]; exact rel.succ l
    split
    · rw [num_add]; exact rel.add l r
    · rw [num_mul]; exact rel.mul l r

#print axioms transport_num
#print axioms numOpens
end Numeric
end StockSponsor.PRA.Delayed
