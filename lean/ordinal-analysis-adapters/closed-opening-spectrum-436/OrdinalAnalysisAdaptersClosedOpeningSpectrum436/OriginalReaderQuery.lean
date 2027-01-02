import ParameterFreeReaders.StreamTotal
import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.Spectrum
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardFiniteEpsilon
import ParameterFreeReadersRank.ChronologicalTreeRank
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture Aperture.Bridge Aperture.Tree Ordinal
open ParameterFreeReaders.Buchholz ParameterFreeReaders.VeblenWitness
open Aperture.Pure.LazyCPS
set_option autoImplicit false

/-- Every original admitted reader, not only a selected cofinal program,
has an actual query rank strictly below the matching finite boundary. -/
theorem sourceQueryStrict {m : Nat} (hm : 0<m) (p : PR 3)
    {t : Term} (h : LevelTyped m [] t .nat) :
    ordinalRank (actualQueryTree (PRSource.literalOp p)
      (closedReader_accessible h.typed (PRSource.literalOp p)))<finiteLevelOrdinal m := by
  let op:=PRSource.literalOp p
  let hc:=closedReader_accessible h.typed op
  have total : ∀ g, ∃ v r, Stream.Eval op g t [] 0 v r :=
    fun g=>Stream.typedEvalTotal h.typed op g 0
  have obs:=prSourceObservation (p:=p) hc total
  obtain ⟨C⟩:=typedNumericPhysical p h
  obtain ⟨d,_,_,_,_,hl⟩:=C.rankTransfer obs
  exact (hl true).trans_lt (allBoardRankStrict m d hm true)

structure LevelReader (m : Nat) where
  dispatch : PR 3
  term : Term
  level : LevelTyped m [] term .nat
noncomputable def LevelReader.queryRank {m : Nat} (r : LevelReader m) : Ordinal :=
  ordinalRank (actualQueryTree (PRSource.literalOp r.dispatch)
    (closedReader_accessible r.level.typed (PRSource.literalOp r.dispatch)))

theorem sourceQueryExact (m : Nat) (hm : 0<m) :
    (⨆ r : LevelReader m,r.queryRank)=finiteLevelOrdinal m := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro r
    exact (sourceQueryStrict hm r.dispatch r.level).le
  · apply le_of_not_gt
    intro h
    obtain ⟨k,hk,hc⟩:=cutTypesLevelCofinal m hm _ h
    let := presentationWellOrder m k hm hk
    let r : LevelReader m := ⟨positiveDispatchPR m k,positiveReader m k hm,positiveReaderLevel m k hm⟩
    have he : r.queryRank=Ordinal.type (presentationRelation m k) :=
      positiveActualComparisonRank m k hm hk
    exact (not_lt_of_ge (Ordinal.le_iSup (fun r : LevelReader m=>r.queryRank) r)) (he.symm ▸ hc)

#print axioms sourceQueryStrict
#print axioms sourceQueryExact
end ParameterFreeReaders.PhysicalPlacement
