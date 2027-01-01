import OrdinalAnalysisAdapters436.ClosedOpeningCapabilities
import GradedClocks.GraphMarker
import FiniteOrderCollapsing.ClockNativeEmbedding
import PaidScripts.Graph.History

/-!
Search terms · physical graph marker | fair receipt extension | closed opening |
fixed collapse marker | structural restriction

For the graph chart freeze the grade and width selectors, then keep every
accepted receipt at every subsequent step. The opening board reads the
underlying digits, so repeated schedule indices remain distinct. For the
collapse use actual fixed-width terms and the original history comparator.
The closed-opening theorem applies at grade zero only.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters436.MarkerRestrictions
open OrdinalAnalysis Capability.Reduction ClosedOpening
open Aperture Aperture.MarkerAddress Aperture.MarkerAddress.Graph

private theorem playExact (d : Nat) (s : StockSponsor.Graph.GState) (w : Word) :
    Arrow.play (Graded.clock 0 d) s w = StockSponsor.Graph.follow 0 d s w := by
  induction w generalizing s with
  | nil => rfl
  | cons _ _ ih =>
    cases s with
    | blocked => rfl
    | run x k => cases k with
      | nil => rfl
      | cons => exact ih _

theorem rawPhysical (i : Index) (w : Word) :
    ClosedOpening.rawLegal i w ↔ KB.valid (Graded.cap 0 i.2 true) w := by
  rw [ClosedOpening.rawLegal, playExact, ← StockSponsor.Graph.index_legal, StockSponsor.Graph.Legal,
    StockSponsor.Graph.index_word]
  rfl

/-- The actual starting address at the end of the two fixed selectors. -/
def header (g d : Nat) := liftWord [g,d]

def charts (g : Nat) : RuleFamily Index Path where
  root i := header g i.2
  legal i p := header g i.2 <+: p ∧ valid interface 0 p = true
  step _ t s := ∃ r u, check interface 0 s = some u ∧ accepts interface u r ∧ t = s ++ [r]

theorem roots (g : Nat) : Capability.Reduction.FamilyRootLegal (charts g) := by
  intro i
  have v : KB.valid (Graded.capOmega true) [g,i.2] := by
    simp [Graded.capOmega, KB.valid]
  refine ⟨List.prefix_refl _, ?_⟩
  change (check interface 0 (liftWord [g,i.2])).isSome = true
  rw [liftedCheck _ v]
  rfl

theorem closed (g : Nat) : Capability.Reduction.FamilyMoveClosed (charts g) := by
  rintro i p _ h ⟨r,u,e,a,rfl⟩
  exact ⟨h.1.trans (List.prefix_append _ _), Option.isSome_iff_exists.mpr
    ⟨_,(step interface 0 u p r e a).1⟩⟩

theorem allStates (g : Nat) : Capability.Reduction.FamilyAllStatesWF (charts g) := by
  intro i
  let code := fun p : (charts g).Carrier i => KB.pack (graphWord p.val)
  have legal (p : (charts g).Carrier i) :
      KB.valid (Graded.capOmega true) (graphWord p.val) = true := by
    have h := p.property.2
    rw [valid, checkExactGraph] at h
    split at h
    · exact (Bool.and_eq_true _ _ |>.mp ‹_›).2
    · contradiction
  apply Subrelation.wf (r := InvImage (fun x y => KB.earlier (Graded.capOmega true) x y = true) code)
  · intro p q h
    simp only [InvImage, code, KB.earlier, KB.unpack_pack, legal, ite_true, Bool.true_and]
    obtain ⟨r,_,_,_,e⟩ := h
    rw [e]
    simpa [graphWord] using KB.earlierExtension (graphWord q.val) (Batch.decode r.1).2
  · exact InvImage.wf code (KB.wf _)

/-- The board checks a suffix, with arbitrary repetitions of its digits. -/
def openingCharts : RuleFamily Index Path where
  root i := header 0 i.2
  legal i p := ∃ w, p = header 0 i.2 ++ w ∧ zeroReceipts w ∧ boardLegal i (graphWord w)
  step i t s := ∃ w j, s = header 0 i.2 ++ w ∧ t = s ++ [(j,0)] ∧
    boardLegal i (graphWord w ++ [(Batch.decode j).2])

private theorem boardCheck {i : Index} {w : Path}
    (hz : zeroReceipts w) (hb : boardLegal i (graphWord w)) :
    check interface 0 (header 0 i.2 ++ w) = some (KB.pack (0 :: i.2 :: graphWord w)) := by
  have v := (rawPhysical i _).mp (actualRestriction.legalSubset i _ hb)
  rw [checkExactGraph]
  have eq : graphWord (header 0 i.2 ++ w) = 0 :: i.2 :: graphWord w := by
    simp [graphWord, header, liftWord, repeatIndex, Batch.decoded]
  have z : zeroReceipts (header 0 i.2 ++ w) = true := by
    simpa [header, liftWord, zeroReceipts] using hz
  rw [eq, z, Bool.true_and, ite_eq_left]
  exact v

theorem chartRoot : Capability.Reduction.RestrictionSameRoot (charts 0) openingCharts :=
  fun _ => rfl

theorem chartSubset : Capability.Reduction.RestrictionLegalSubset (charts 0) openingCharts := by
  rintro i _ ⟨w,rfl,z,b⟩
  exact ⟨List.prefix_append _ _, Option.isSome_iff_exists.mpr ⟨_,boardCheck z b⟩⟩

theorem chartMoves : Capability.Reduction.RestrictionStepSubset (charts 0) openingCharts := by
  rintro i _ _ ⟨w,rfl,z,b⟩ _ ⟨v,j,e,rfl,ht⟩
  have eq := List.append_cancel_left e
  subst v
  refine ⟨(j,0),_,boardCheck z b,(acceptsExactGraph _ j 0).mpr ⟨rfl,?_⟩,rfl⟩
  exact (rawPhysical i _).mp (actualRestriction.legalSubset i _ ht)

open FiniteTrace.ClockNative

/-- The large family moves by one accepted digit in the fixed marker image. -/
def markers : RuleFamily Index (StagedBH.Term Trace) where
  root i := mark 0 i.2 []
  legal i := (fixedMarkerOrder 0 i.2).legal
  step i t s := ∃ w a, s = mark 0 i.2 w ∧ t = mark 0 i.2 (w ++ [a]) ∧
    accepted 0 i.2 (w ++ [a])

def openingMarkers : RuleFamily Index (StagedBH.Term Trace) where
  root i := mark 0 i.2 []
  legal i s := ∃ w, boardLegal i w ∧ mark 0 i.2 w = s
  step i t s := ∃ w a, s = mark 0 i.2 w ∧ t = mark 0 i.2 (w ++ [a]) ∧
    boardLegal i (w ++ [a])

theorem markerRoot : Capability.Reduction.RestrictionSameRoot markers openingMarkers :=
  fun _ => rfl

private theorem boardAccepted {i : Index} {w : Word} (h : boardLegal i w) :
    accepted 0 i.2 w = true :=
  (accepted_exact _ _ _).trans ((rawPhysical i w).mp (actualRestriction.legalSubset i _ h))

theorem markerSubset : Capability.Reduction.RestrictionLegalSubset markers openingMarkers := by
  rintro i _ ⟨w,hw,rfl⟩
  exact ⟨w,boardAccepted hw,rfl⟩

theorem markerMoves : Capability.Reduction.RestrictionStepSubset markers openingMarkers := by
  rintro i _ _ _ _ ⟨w,a,rfl,rfl,h⟩
  exact ⟨w,a,rfl,rfl,boardAccepted h⟩

/-- Both restricted families contain the actual launch and carry every
legal opening-board extension. The graph also retains off-diagonal indices. -/
def diagonal (i : Index) (w : Word) := header 0 i.2 ++ liftWord w

theorem bothLegal {i : Index} {w : Word} (hw : boardLegal i w) :
    openingCharts.legal i (diagonal i w) ∧ openingMarkers.legal i (mark 0 i.2 w) := by
  refine ⟨⟨liftWord w, rfl, ?_, ?_⟩, ⟨w,hw,rfl⟩⟩
  · simp [zeroReceipts, liftWord]
  · simpa [graphWord, liftWord, repeatIndex, Batch.decoded, List.map_map, Function.comp_def]
      using hw

theorem bothSteps {i : Index} {w : Word} {a : Nat} (ht : boardLegal i (w ++ [a])) :
    openingCharts.step i (diagonal i (w ++ [a])) (diagonal i w) ∧
    openingMarkers.step i (mark 0 i.2 (w ++ [a])) (mark 0 i.2 w) := by
  refine ⟨⟨liftWord w, repeatIndex a, rfl, ?_, ?_⟩, ⟨w,a,rfl,rfl,ht⟩⟩
  · simp [diagonal, liftWord]
  · simpa [graphWord, liftWord, repeatIndex, Batch.decoded, List.map_map, Function.comp_def]
      using ht

theorem launches (i : Index) (a : Nat) :
    boardLegal i [] ∧ boardLegal i [a] :=
  ⟨familyRootLegal i, Graded.Port.arrowPart i.1 i.2 [a] rfl⟩

theorem belowEndpoint {i : Index} {s t : StagedBH.Term Trace}
    (h : openingMarkers.step i t s) :
    StagedBH.compare spec t s = .lt ∧ StagedBH.compare spec t (endpoint 0 i.2) = .lt := by
  obtain ⟨w,a,rfl,rfl,hw⟩ := h
  exact (legal_physical_step (Nat.le_refl _) ((rawPhysical i w).mp
    (actualRestriction.legalSubset i _ (boardPrefix i.1 i.2 w [a] hw)))
    ((rawPhysical i _).mp (actualRestriction.legalSubset i _ hw))).2.2

end OrdinalAnalysisAdapters436.MarkerRestrictions
