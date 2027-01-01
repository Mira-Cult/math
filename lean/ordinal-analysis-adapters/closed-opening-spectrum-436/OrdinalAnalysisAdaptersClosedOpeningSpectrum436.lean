import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSharpActual
import ParameterFreeReadersPhysicalRank.CPS.ConventionalRank
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardPsiBoundary
set_option autoImplicit false
namespace ParameterFreeReaders.PhysicalPlacement
open Ordinal Aperture Aperture.Tree Aperture.Graded Aperture.Graded.Port
open Aperture.Graded.Port.Numerical Aperture.KB
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.ID.OpenProgress
open NativeQuery.TreeOrdinalInterpretation
noncomputable section

/-- The native recursive measurement is the standard relation rank of
the same actual immediate-child tree. -/
theorem nativeRankRead (t : Tree Nat) : rank t=ordinalRank t := by
  induction t with
  | leaf=>exact ordinalRankLeaf.symm
  | node f ih=>
    rw [ordinalRankNode]
    change (⨆ i,rank (f i)+1)=_
    simp only [ih]

def allBoardRank (m d : Nat) (full : Bool) : Ordinal :=
  ordinalRank (branch (fun op=>full || boardPrompt op) start (accessible (boardStops m d)))

theorem allBoardRankStrict (m d : Nat) (hm : 0<m) (full : Bool) :
    allBoardRank m d full<finiteLevelOrdinal m := by
  unfold allBoardRank
  rw [←nativeRankRead]
  exact actualBoardSharpRank m d hm full

theorem boardRankBelowType (m d : Nat) (hm : 0<m) (full : Bool) :
    allBoardRank m d full<Ordinal.type (K m d).lt := by
  unfold allBoardRank
  rw [←nativeRankRead]
  have e := mono (boardPosition hm d full)
  rw [positionRank] at e
  exact e.trans_lt (Ordinal.typein_lt_type (K m d).lt (pack []))

/-- Every fixed positive opening level has the exact all-choice
physical rank supremum, for either of its two observations. -/
theorem allBoardLevelSup (m : Nat) (hm : 0<m) (full : Bool) :
    (⨆ d : Nat,allBoardRank m d full)=finiteLevelOrdinal m := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro d
    exact (allBoardRankStrict m d hm full).le
  · apply le_of_not_gt
    intro h
    obtain ⟨d,_,_,_,_,hl⟩:=physicalLevelCofinal m hm _ h
    exact (not_lt_of_ge (Ordinal.le_iSup (fun d=>allBoardRank m d full) d)) (hl full)

/-- The actual padded all-natural KB presentations have the same
supremum, without identifying any individual tree rank with its type. -/
theorem allBoardOrderLevelSup (m : Nat) (hm : 0<m) :
    (⨆ d : Nat,Ordinal.type (K m d).lt)=finiteLevelOrdinal m := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro d
    exact (actualHistoryTypeSharpFinite m d hm).le
  · rw [←allBoardLevelSup m hm true]
    apply Ordinal.iSup_le
    intro d
    exact (boardRankBelowType m d hm true).le.trans
      (Ordinal.le_iSup (fun d=>Ordinal.type (K m d).lt) d)

theorem allBoardLevelSupPsi (m : Nat) (hm : 0<m) (full : Bool) :
    (⨆ d : Nat,allBoardRank m d full)=
      ClassicalBuchholz.Full.psi (some 0) (ClassicalBuchholz.marker (m+1)) :=
  (allBoardLevelSup m hm full).trans (finiteLevelOrdinaryPsi m hm)

theorem allBoardOrderLevelSupPsi (m : Nat) (hm : 0<m) :
    (⨆ d : Nat,Ordinal.type (K m d).lt)=
      ClassicalBuchholz.Full.psi (some 0) (ClassicalBuchholz.marker (m+1)) :=
  (allBoardOrderLevelSup m hm).trans (finiteLevelOrdinaryPsi m hm)

theorem allBoardUnionSup (full : Bool) :
    (⨆ m : {m : Nat // 0<m},⨆ d : Nat,allBoardRank m.val d full)=countableBuchholzOrdinal := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro m
    rw [allBoardLevelSup m.val m.property full]
    exact (Ordinal.typein_lt_type countableRelation _).le
  · apply le_of_not_gt
    intro h
    obtain ⟨m,hm,d,_,_,_,_,hl⟩:=physicalUnionCofinal _ h
    have hd := Ordinal.le_iSup (fun d=>allBoardRank m d full) d
    have hm' := Ordinal.le_iSup (fun m : {m : Nat // 0<m}=>⨆ d : Nat,allBoardRank m.val d full) ⟨m,hm⟩
    exact (not_lt_of_ge (hd.trans hm')) (hl full)

theorem allBoardOrderUnionSup :
    (⨆ m : {m : Nat // 0<m},⨆ d : Nat,Ordinal.type (K m.val d).lt)=countableBuchholzOrdinal := by
  rw [←allBoardUnionSup true]
  congr 1
  funext m
  rw [allBoardOrderLevelSup m.val m.property,allBoardLevelSup m.val m.property true]

theorem allBoardUnionSupPsi (full : Bool) :
    (⨆ m : {m : Nat // 0<m},⨆ d : Nat,allBoardRank m.val d full)=
      ClassicalBuchholz.Full.psi (some 0) ClassicalBuchholz.Full.omegaMarker :=
  (allBoardUnionSup full).trans countableOrdinaryBoundary

theorem allBoardOrderUnionSupPsi :
    (⨆ m : {m : Nat // 0<m},⨆ d : Nat,Ordinal.type (K m.val d).lt)=
      ClassicalBuchholz.Full.psi (some 0) ClassicalBuchholz.Full.omegaMarker :=
  allBoardOrderUnionSup.trans countableOrdinaryBoundary

#print axioms allBoardLevelSupPsi
#print axioms allBoardOrderLevelSupPsi
#print axioms allBoardUnionSupPsi
#print axioms allBoardOrderUnionSupPsi
end
end ParameterFreeReaders.PhysicalPlacement
