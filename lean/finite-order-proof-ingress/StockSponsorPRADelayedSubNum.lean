import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedNumTransport

/-!
**Search terms** · actual shiftNPR and substNPR | witness replacement under binders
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


theorem shift_num (b path w : M) (h : at1 nominalScope b = O) :
    numeral (nest b path) (at2 shiftNPR w (amount Z path)) = numeral b w := by
  let f : PR 2 := src1 0 (Aperture.Code.add (.proj 0) (.proj 1))
  symm
  refine transport_num numEq b (nest b path) (some (f,amount Z path)) ?_ w
  intro i
  change _ = numeral _ (at2 f i _)
  have step : at2 f i (amount Z path) = node1M 0 (i ⊕ₚ amount Z path) := by
    unfold at2 f
    rw [src_one,addE,Equations.proj,Equations.proj]; rfl
  rw [step,num_var,outer,raised_name _ _ _ _ h]

theorem replace_num (b path w i : M) :
    numeral (nest b path) (at2 substNVar i (pairN (amount Z path) w)) =
      replaceName (numeral (nest b path) w) b path Z i := by
  let k := amount (Z : M) path
  have e : at2 substNVar i (pairN k w) =
      if i = k then w else cond (i ⊖ₚ k) (node1M 0 i) (node1M 0 (Aperture.PRA.P i)) := by
    let v := push i (push (pairN k w) Fin.elim0)
    have v0 : v 0 = i := rfl
    have v1 : v 1 = pairN k w := rfl
    change eval substNVar v = _
    unfold substNVar
    simp only [equalEval,oneE,chooseE,src_one,subE,predE,Equations.proj,v0,v1,fE,gE,fstPair,sndPair]
  dsimp only [replaceName]
  rw [e]
  by_cases z : i = k
  · rw [ite_eq_left z,ite_eq_left z]
  rw [ite_eq_right z,ite_eq_right z]
  by_cases le : i ⊖ₚ k = Z
  · rw [le,condZ,num_var,condZ]
  · rw [condNZ le,condNZ le,num_var]

theorem subst_num (b path w a : M) (h : at1 nominalScope b = O) :
    Opens (numeral b w) (depth path) (numeral (nest (bindScope Z b) path) a)
      (numeral (nest b path) (at2 substNPR a
        (pairN (amount Z path) (at2 shiftNPR w (amount Z path))))) := by
  let u := at2 shiftNPR w (amount Z path)
  refine transport_num (numOpens _ _) _ _ (some (substNVar,pairN (amount Z path) u)) ?_ a
  intro i
  dsimp only
  rw [replace_num,show numeral (nest b path) u = numeral b w from shift_num _ _ _ h]
  apply opens_same _ _ _ _ _ h
  exact (stable_num numFrame (pairN Z b) (by rw [numFrame,Rep_second_M,Rep_ofInput_M,sndPair]; exact h) w).2

theorem keep_num (v b path s a : M) (h : at1 nominalScope b = O) (ne : s ≠ Z) :
    Opens v (depth path) (numeral (nest (bindScope s b) path) a) (numeral (nest b path) a) :=
  transport_num (numOpens _ _) _ _ none (fun _ => opens_other _ _ _ _ _ _ h ne) a

#print axioms shift_num
#print axioms subst_num
#print axioms keep_num
end Numeric
end StockSponsor.PRA.Delayed
