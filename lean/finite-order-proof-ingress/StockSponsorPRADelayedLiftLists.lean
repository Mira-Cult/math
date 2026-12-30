import StockSponsorPRADelayedBinaryQF
import StockSponsorPRADelayedStrong
import StockD4QuantNominalAtoms
import StockSponsorPRADelayedSeqParse

/-!
**Search terms** · seqLiftPR | signed sequent transport | both side contexts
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


open StockD4SourceRoofFactor (posList negList pos_cons neg_cons)
open StockD4OldRootSigned (FmPR)
open StockWordFields (nth)

theorem lift_vec_cons (a r s : M) :
    at2 liftVectorPR (consN a r) s = consN (at3 fullLiftPR a s Z) (at2 liftVectorPR r s) := by
  unfold liftVectorPR
  rw [mapVec_cons]
  congr 1
  unfold at2
  rw [threeE,Equations.proj,Equations.proj,Equations.zero]
  rfl

theorem lift_lists (p c q d b u s X : M) (ok : Parsed .forms X) :
    let w := pairN p (pairN c b)
    let v := pairN q (pairN d (held s u b))
    posList (at2 liftVectorPR X s) v = posList X w ∧
    negList (at2 liftVectorPR X s) v = negList X w ∧
    at1 lenPR (at2 liftVectorPR X s) = at1 lenPR X := by
  intro w v
  refine strongQF (fun r => Parsed .forms r →
    posList (at2 liftVectorPR r s) v = posList r w ∧
    negList (at2 liftVectorPR r s) v = negList r w ∧
    at1 lenPR (at2 liftVectorPR r s) = at1 lenPR r) ?_ ?_ X ok
  · unfold posList negList Parsed; pra_matrix
  intro r ih h
  by_cases z : r = Z
  · rw [z,liftVectorPR,mapVec_Z]
    simp only [posList,negList,mapVec_Z,and_self]
  obtain ⟨a,t,rfl⟩ : ∃ a t, r = consN a t := ⟨_,_,(cons_eta r z).symm⟩
  obtain ⟨fa,ft⟩ := StockModelSourceGrammar.forms_cons a t h
  obtain ⟨l,n,k⟩ := ih _ (consGrows _ _) ft
  have eq := lift_formula a b s u fa
  unfold render at eq
  unfold w v at *
  rw [lift_vec_cons,pos_cons,pos_cons,neg_cons,neg_cons,eq,l,n,lenPR_cons,lenPR_cons,k]
  exact ⟨rfl,rfl,rfl⟩

theorem seq_lift (Q s : M) :
    nth (at2 seqLiftPR Q s) 0 = at2 liftVectorPR (nth Q 0) s ∧
    nth (at2 seqLiftPR Q s) 1 = at2 liftVectorPR (nth Q 1) s := by
  have e : at2 seqLiftPR Q s =
      consN (at2 liftVectorPR (nth Q 0) s) (consN (at2 liftVectorPR (nth Q 1) s) Z) := by
    unfold at2 seqLiftPR
    simp only [pushE,twoE,StockWordFields.field_model,Equations.proj,Equations.zero]
    rfl
  rw [e]
  simp only [nth,StockWordFields.tailN,headCons,tailCons,and_self]

#print axioms lift_lists
#print axioms seq_lift
end Numeric
end StockSponsor.PRA.Delayed
