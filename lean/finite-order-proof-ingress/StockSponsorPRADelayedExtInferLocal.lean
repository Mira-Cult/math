import StockD4LeafInfer

/-! Source-only: the actual authored inference program commits to its
existing Ext clause on the original q24 scalar. This is a local machine
equation only, before whole-inference lookup and the signed roof lift. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtInferLocal
open Aperture.Bridge (PR)
open Aperture.Code (inc)
open Aperture.PRA
open StockLegacyInitGate (equalEval)
open StockStackGo (lit_eq)
open StockWordFields (const_model)
open StockIndexedSourcePRScope (srcTag srcField)
open StockIndexedSourcePRTermCheck (allowed)
open StockIndexedSourcePRInferTheory (theoryPR strict extPR)
open StockD4LeafInfer (tagWord tag_eval)

variable {M : Type} [Ops M] [Model M]

def extClause : PR 2 :=
  let s := srcField (PR.proj 0) 0
  strict (allowed (inc s) (PR.proj 1)) (StockIndexedSourcePRInferTheory.right (extPR s))

theorem localExact (liftFm : PR 3) (substFm : PR 4) (p c : M) (tag : tagWord p = lit 24) :
    at2 (theoryPR liftFm substFm) p c = at2 extClause p c := by
  let v := push p (push c Fin.elim0)
  have p0 : v 0 = p := rfl
  have op : eval (srcTag (PR.proj 0)) v = lit 24 := by
    rw [show srcTag (PR.proj 0 : PR 2) =
      StockIndexedSourcePRBounds.srcTag (PR.proj 0) from rfl,tag_eval,Equations.proj,p0,tag]
  change eval (theoryPR liftFm substFm) v = eval extClause v
  unfold theoryPR extClause
  simp (config := {decide := true}) only
    [StockIndexedSourcePRScope.testTag,equalEval,op,const_model,lit_eq,ite_false,ite_true]

#print axioms localExact
end StockSponsor.PRA.Delayed.ExtInferLocal
