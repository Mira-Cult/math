import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardRootSimulation
import ParameterFreeReadersRank.VeblenWitness.ActualQueryTree
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open Aperture.Graded ParameterFreeReaders ReturnTree
open ParameterFreeReaders.VeblenWitness
open ParameterFreeReaders.Stream
open Aperture.Tree

theorem noDrawClassifier (c : Config) (h : ∀ e k,c≠.eval .draw e k) : isDraw c=false := by
  cases c with
  | eval t e k => cases t <;> first | rfl | exact False.elim (h _ _ rfl)
  | _ => rfl

/-- Our return-sensitive tree retains exactly the same numerical
query nodes as the already published original CBV query tree. -/
theorem readerTreeExact {op : ParameterFreeReaders.Op} {c : Config} (h : Acc (Step op) c) :
    (readerTree op c h).erase = actualQueryTree op h := by
  induction h with
  | intro c hh ih =>
    cases e : head op c with
    | done v =>
      have hc:=headDone op c v e
      subst c
      rw [readerTreeDone,queryTreeDone]
      rfl
    | draw es k =>
      have hc:=headDraw op c es k e
      subst c
      rw [readerTreeDraw,queryTreeDraw op _ rfl]
      change Aperture.Tree.node _=Aperture.Tree.node _
      apply congrArg Aperture.Tree.node
      funext n
      exact ih _ (.draw (n:=n))
    | next d =>
      obtain ⟨_,hn,hp⟩:=headNextInfo op c d e
      rw [readerTreeNext _ e,queryTreePrivate op _ (noDrawClassifier c hn) hp]
      exact ih _ (headNext op c d e)
    | stuck =>
      obtain ⟨_,hn,hp⟩:=headStuck op c e
      rw [readerTreeStuck _ e,queryTreeUnfold,dite_eq_right (by rw [noDrawClassifier c hn]; decide)]
      split
      · rfl
      · rename_i d hd
        rw [hp] at hd
        contradiction

theorem actualBoardPublishedQueryUpper (m d : Nat) (op : ParameterFreeReaders.Op) :
    branch (fun _=>true) (start : Position) (accessible (boardStops m d)) ≼
      actualQueryTree op (closedReader_accessible (boardReaderDirTyped m d) op) := by
  rw [←readerTreeExact]
  exact actualBoardTreeUpper m d op _

#print axioms actualBoardPublishedQueryUpper
end Aperture.Graded.Port.DirectReader
