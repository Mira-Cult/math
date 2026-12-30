import StockSponsorPRADelayedEigenIds
import StockSponsorPRADelayedLiftLists
import StockSponsorPRADelayedAfterWitness
import StockD4DelayedEigenInfer
import StockSponsorPRADelayedFamily

/-!
**Search terms** · allR exL | lifted child sequent | inversion and scope
-/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.Eigen
open Aperture.Bridge (PR)
open Aperture.Code
open Aperture.PRA
open StockModelCutInferRow (input4)
open StockModelCutInference (seqM)
open StockWordFields (nth field_model push_model const_model)
open StockLegacyInitGate (equalEval)
open StockIndexedSourcePRScope (srcTag srcField testTag)
open StockIndexedSourcePRLift (seqLiftPR)
open StockIndexedSourcePRInferTheory (strict seqPR)
open StockIndexedSourcePRInferQuant (quantPR)
open StockIndexedSourcePRNumTransform (src2 buildNode)
open StockIndexedSourcePRInferLocal (fCons)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]


open StockIndexedSourcePRSubst (fullSubPR)
open StockIndexedSourcePRTermCheck (termHasPR)
open StockIndexedSourcePRInferQuant (pick suffix)
open StockModelInferTableAt (at_three)
open StockIndexedSourcePRInferTheory (four)


open StockModelSourceGrammar (Parsed proof_node pickModel cannot_zero)
open StockSponsorSourceWordCheck (clauses)
open StockSponsor.Static.Occurrence (inferAt)
open StockD4InferChildEquation (childTable)
open Numeric (guard term slot bindScope)

theorem operands (ex : Bool) (p : M) (parse : Parsed .proof p)
    (tag : Aperture.PRA.head p = lit (tagOf ex)) :
    Parsed .formula (nth p 2) ∧ Parsed .sequent (nth p 3) := by
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ parse)
  have m := (proof_node _ _).mp (show Parsed .proof (consN (Aperture.PRA.head p) (Aperture.PRA.tail p))
    from (StockPairRaw.cons_eta p nz).symm ▸ parse)
  rw [tag] at m
  cases ex <;> simp (config := {decide := true}) only [tagOf,clauses,pickModel,StockStackGo.lit_eq,
    ite_false,ite_true] at m <;> exact ⟨m.2.2.1,m.2.2.2.1⟩

theorem ready (ex : Bool) (p c b : M) (h : Source (tagOf ex) p c b) :
    let s := nth p 1
    let A := nth p 2
    let Q := nth p 3
    at1 inferAt.out.pr (pairN p (pairN c b)) = eigTop ex s A Q ∧
    at3 childTable p c Z = eigBelow ex s A Q ∧
    Parsed .forms (nth Q 0) ∧ Parsed .forms (nth Q 1) ∧
    ∀ n, plugM (ePM s n) Z (render A (bindScope s b)) = render A (Numeric.held s (ePM s n) b) := by
  obtain ⟨parse,tag,live,_,nom⟩ := h
  have tr := StockD4InferChildEquation.source p c b parse
  rw [tr] at live
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ parse)
  obtain ⟨output,selected⟩ := infer_eigen p c _ _ ex tag nz live
  obtain ⟨fm,seq⟩ := operands ex p parse tag
  obtain ⟨l,r⟩ := StockModelSourceGrammar.sequent_lists _ seq
  exact ⟨tr.trans output,selected,l,r,fun n => Numeric.open_eigen _ _ _ n fm nom⟩

#print axioms ready
end StockSponsor.PRA.Delayed.Eigen
