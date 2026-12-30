import StockD4InferStrict
import StockSponsorPRADelayedExtInferLocal

/-! Source-only: the genuine model occurrence inference (not a supplied
sequent) selects q24 and ignores the unused child slots, then actual
success certifies the original one-succedent Ext formula circuit. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtOccurrence
open Aperture.Bridge (PR)
open Aperture.Code (inc)
open Aperture.PRA
open StockModelSourceGrammar (Parsed cannot_zero)
open StockModelCutInferRow (input4)
open StockD4InferChildEquation (source childTable)
open StockD4InferStrict (compare tag4)
open StockD4SourceHeight (tag_head)
open StockD4LeafInfer (tagWord)
open StockIndexedSourcePRInferAllHeads (localAll)
open StockIndexedSourcePRInferTheory (theoryPR strict extPR)
open StockIndexedSourcePRTermCheck (allowed)
open StockIndexedSourcePRScope (srcField)
open StockLegacyInitGate (equalEval)
open StockSponsor.Static.Occurrence (inferAt)
open ExtInferLocal (extClause)

variable {M : Type} [Ops M] [Model M]

theorem originalInference (p c b : M) (parse : Parsed .proof p) (tag : Aperture.PRA.head p = lit 24) :
    at1 inferAt.out.pr (pairN p (pairN c b)) = at2 extClause p c := by
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ parse)
  let L := at3 childTable p c Z
  let R := at3 childTable p c O
  rw [source p c b parse]
  change eval localAll (input4 p c L R) = _
  unfold localAll
  rw [compare _ 24 19 _ _ _ (tag4 p c L R 24 tag nz),ite_eq_right (by decide : ¬ 24 < 19),
    compare _ 24 23 _ _ _ (tag4 p c L R 24 tag nz),ite_eq_right (by decide : ¬ 24 < 23),
    twoE,Equations.proj,Equations.proj]
  exact ExtInferLocal.localExact _ _ p c ((tag_head p nz).trans tag)

def permits : PR 2 := allowed (inc (srcField (PR.proj 0) 0)) (PR.proj 1)
def conclusion : PR 2 := StockIndexedSourcePRInferTheory.right (extPR (srcField (PR.proj 0) 0))

theorem acceptedOriginal (p c b : M) (parse : Parsed .proof p) (tag : Aperture.PRA.head p = lit 24)
    (live : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z) :
    at2 permits p c = O ∧ at1 inferAt.out.pr (pairN p (pairN c b)) = at2 conclusion p c := by
  classical
  have chosen := originalInference p c b parse tag
  have actual : at2 extClause p c = if at2 permits p c = O then at2 conclusion p c else Z := by
    unfold at2 extClause strict permits conclusion
    rw [equalEval,incE,Equations.zero]
    let a := eval (allowed (inc (srcField (PR.proj 0) 0)) (PR.proj 1)) (push p (push c Fin.elim0))
    by_cases e : a = (O : M)
    · have e' : a = S Z := e
      rw [ite_eq_left e'] <;> first | rw [ite_eq_left e] | rfl
    · have e' : a ≠ S Z := e
      rw [ite_eq_right e'] <;> first | rw [ite_eq_right e] | rfl
  by_cases good : at2 permits p c = O
  · exact ⟨good,chosen.trans (actual.trans (ite_eq_left good))⟩
  · exact False.elim (live (chosen.trans (actual.trans (ite_eq_right good))))

#print axioms originalInference
#print axioms acceptedOriginal
end StockSponsor.PRA.Delayed.ExtOccurrence
