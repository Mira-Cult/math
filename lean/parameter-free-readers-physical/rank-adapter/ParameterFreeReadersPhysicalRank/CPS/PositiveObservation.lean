import ParameterFreeReadersPhysicalRank.CPS.PositiveTrace
import GradedClocks.Realization.CPS.Observation
import ParameterFreeReadersRank.VeblenWitness.ActualQueryTree

namespace ParameterFreeReaders.Buchholz
open Aperture Aperture.Pure Aperture.Pure.LazyCPS Aperture.Bridge
open ParameterFreeReaders.VeblenWitness
set_option autoImplicit false

/-- Transfer the complete numerical query tree of an independently
typed original source to its pure continuation translation, not only
its rank or individual terminating runs. -/
theorem prSourceObservation {p : PR 3} {t : ParameterFreeReaders.Term}
    (h : Acc (Step (PRSource.literalOp p)) (.eval t [] .done))
    (total : ∀ g, ∃ v r, Stream.Eval (PRSource.literalOp p) g t [] 0 v r) :
    Sees (LazyCPS.code (PRSource.elaborate p t) Pure.T.var (.lam .z))
      (actualQueryTree (PRSource.literalOp p) h) := by
  apply seesOfTraces (q:=0)
  intro g
  obtain ⟨v,r,he⟩:=total g
  have hEnd := VeblenWitness.Trace.queryTreeEnd (Stream.evalTrace he .done) h
  rw [queryTreeDone] at hEnd
  have heq : ∀ t : Tree Nat, ∀ q, endIndex t g q=treeEnd t g q := by
    intro t
    induction t with
    | leaf => intro q; rfl
    | node f ih => intro q; exact ih (g q) (q+1)
  rw [heq,hEnd]
  exact PRSource.sourcePureTrace he

theorem positiveCPSObservation (m k : Nat) (hm : 0<m) (hk : 0<k) :
    Sees (positiveCPS m k hm)
      (actualQueryTree (positiveReaderOp m k)
        (closedReader_accessible (positiveReaderLevel m k hm).typed (positiveReaderOp m k))) := by
  apply prSourceObservation (p:=positiveDispatchPR m k)
  intro g
  obtain ⟨i,r,_,he⟩:=positiveReaderCorrect m k hm hk g
  exact ⟨.num i,r,he⟩

theorem cutCPSObservation {m k : Nat} (d : CutTIProgram m k) :
    Sees (cutCPS d)
      (actualQueryTree (cutReaderOp m k)
        (closedReader_accessible d.readerLevel.typed (cutReaderOp m k))) := by
  apply prSourceObservation (p:=cutDispatchPR m k)
  intro g
  obtain ⟨i,r,_,he⟩:=d.readerCorrect g
  exact ⟨.num i,r,he⟩

#print axioms prSourceObservation
#print axioms positiveCPSObservation
#print axioms cutCPSObservation
end ParameterFreeReaders.Buchholz
