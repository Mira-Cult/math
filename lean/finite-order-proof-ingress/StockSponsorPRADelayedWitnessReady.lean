import StockSponsorPRADelayedWitnessInfer

/-!
**Search terms** · witness premises | exact child body | allL exR scope
-/
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace StockSponsor.PRA.Delayed.Witness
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
    Parsed .formula (nth p 2) ∧ Parsed .term (nth p 3) := by
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ parse)
  have m := (proof_node _ _).mp (show Parsed .proof (consN (Aperture.PRA.head p) (Aperture.PRA.tail p))
    from (StockPairRaw.cons_eta p nz).symm ▸ parse)
  rw [tag] at m
  cases ex <;> simp (config := {decide := true}) only [tagOf,clauses,pickModel,StockStackGo.lit_eq,
    ite_false,ite_true] at m <;> exact ⟨m.2.2.1,m.2.2.2.1⟩

structure Ready (ex : Bool) (p c b l : M) : Prop where
  output : at1 inferAt.out.pr (pairN p (pairN c b)) = top ex (nth p 1) (nth p 2) l
  typed : at3 termHasPR (nth p 3) (nth p 1) c = O
  selected : face ex l = consN (body (nth p 1) (nth p 2) (nth p 3)) (Aperture.PRA.tail (face ex l))
  checked : at2 termOkPR (nth p 1) (term (nth p 3) b) = O
  test : plugM (term (nth p 3) b) Z (guard (nth p 1) (slot 0)) = guard (nth p 1) (term (nth p 3) b)
  opened : plugM (term (nth p 3) b) Z (render (nth p 2) (bindScope (nth p 1) b)) =
    render (body (nth p 1) (nth p 2) (nth p 3)) b

theorem ready (ex : Bool) (p c b : M) (h : Source (tagOf ex) p c b) :
    Ready ex p c b (at3 childTable p c Z) := by
  obtain ⟨parse,tag,live,_,nom⟩ := h
  have tr := StockD4InferChildEquation.source p c b parse
  rw [tr] at live
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ parse)
  obtain ⟨output,typed,selected⟩ := infer_witness p c _ _ ex tag nz live
  obtain ⟨fm,tm⟩ := operands ex p parse tag
  obtain ⟨safe,test⟩ := Numeric.witness_guard (nth p 1) _ _ tm nom
  exact ⟨tr.trans output,typed,selected,safe,test,
    Numeric.open_fullSub _ _ _ _ fm tm nom (Numeric.has_level _ _ _ typed)⟩

#print axioms ready
end StockSponsor.PRA.Delayed.Witness
