import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryClausePRA
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreeHistoryModel
open ParameterFreeReaders.Numeric (augmentedHistoryPR)
open ParameterFreeReaders.Numeric.HistoryCone (validPR conePR outsidePR)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relationLiteral Atom)
local notation "H[" p "," t "]" => augmentedHistoryPR p t

theorem padModel (p : PR 3) (t : ParameterFreeReaders.Term) (z y : NTerm)
    {M : Type} [Ops M] [Model M] (ν : Nat→M)
    (hp:(praLiteral H[p,t] p (.arith ltSymbol [.num 0,z] true)).holds ν)
    (hl:(praLiteral H[p,t] p (.arith 0 [y,z] true)).holds ν)
    (hv:¬validM p t ((praNTerm z).val ν)) :
    (praNTerm y).val ν≠Z ∧ ¬validM p t ((praNTerm y).val ν) ∧ (praNTerm y).val ν<ₚ (praNTerm z).val ν := by
  have hz := (ltAtomModel H[p,t] p (.num 0) z ν).mp hp
  rw [modelNTermZero] at hz
  exact invalidPredecessorM ((posLtM _).mp hz) hv ((histAtomM p t y z ν).mp hl)

theorem padPositivePRA (p : PR 3) (t : ParameterFreeReaders.Term) (z y : NTerm) :
    ClauseProof H[p,t] p [(relationLiteral (validPR p t) [z]).form true,.arith ltSymbol [.num 0,y] true,
      .arith ltSymbol [.num 0,z] false,.arith 0 [y,z] false] := by
  apply historyAtomsModel p t [relationLiteral (validPR p t) [z],⟨ltSymbol,[.num 0,y]⟩] [⟨ltSymbol,[.num 0,z]⟩,⟨0,[y,z]⟩]
  intro M _ _ ν hs
  by_cases hv:validM p t ((praNTerm z).val ν)
  · exact ⟨_,by simp,(relValidM p t z ν).mpr hv⟩
  · have hm:=padModel p t z y ν (hs ⟨ltSymbol,[.num 0,z]⟩ (by simp)) (hs ⟨0,[y,z]⟩ (by simp)) hv
    refine ⟨⟨ltSymbol,[.num 0,y]⟩,by simp,(ltAtomModel H[p,t] p (.num 0) y ν).mpr ?_⟩
    rw [modelNTermZero]; exact (posLtM _).mpr hm.1

theorem padValidPRA (p : PR 3) (t : ParameterFreeReaders.Term) (z y : NTerm) :
    ClauseProof H[p,t] p [(relationLiteral (validPR p t) [z]).form true,
      .arith ltSymbol [.num 0,z] false,.arith 0 [y,z] false,(relationLiteral (validPR p t) [y]).form false] := by
  apply historyAtomsModel p t [relationLiteral (validPR p t) [z]]
    [⟨ltSymbol,[.num 0,z]⟩,⟨0,[y,z]⟩,relationLiteral (validPR p t) [y]]
  intro M _ _ ν hs
  by_cases hv:validM p t ((praNTerm z).val ν)
  · exact ⟨_,by simp,(relValidM p t z ν).mpr hv⟩
  · have hm:=padModel p t z y ν (hs ⟨ltSymbol,[.num 0,z]⟩ (by simp)) (hs ⟨0,[y,z]⟩ (by simp)) hv
    exact False.elim (hm.2.1 ((relValidM p t y ν).mp (hs _ (by simp))))

theorem padLtPRA (p : PR 3) (t : ParameterFreeReaders.Term) (z y : NTerm) :
    ClauseProof H[p,t] p [(relationLiteral (validPR p t) [z]).form true,.arith ltSymbol [y,z] true,
      .arith ltSymbol [.num 0,z] false,.arith 0 [y,z] false] := by
  apply historyAtomsModel p t [relationLiteral (validPR p t) [z],⟨ltSymbol,[y,z]⟩] [⟨ltSymbol,[.num 0,z]⟩,⟨0,[y,z]⟩]
  intro M _ _ ν hs
  by_cases hv:validM p t ((praNTerm z).val ν)
  · exact ⟨_,by simp,(relValidM p t z ν).mpr hv⟩
  · have hm:=padModel p t z y ν (hs ⟨ltSymbol,[.num 0,z]⟩ (by simp)) (hs ⟨0,[y,z]⟩ (by simp)) hv
    exact ⟨⟨ltSymbol,[y,z]⟩,by simp,(ltAtomModel H[p,t] p y z ν).mpr hm.2.2⟩

theorem rootOutsidePositivePRA (p : PR 3) (t : ParameterFreeReaders.Term) (y : NTerm) :
    ClauseProof H[p,t] p [.arith ltSymbol [.num 0,y] true,(relationLiteral (outsidePR p t) [.num 1,y]).form false] := by
  apply historyAtomsModel p t [⟨ltSymbol,[.num 0,y]⟩] [relationLiteral (outsidePR p t) [.num 1,y]]
  intro M _ _ ν hs
  have h:=(relOutsideM p t (.num 1) y ν).mp (hs _ (by simp))
  refine ⟨⟨ltSymbol,[.num 0,y]⟩,by simp,(ltAtomModel H[p,t] p (.num 0) y ν).mpr ?_⟩
  rw [modelNTermZero];exact (posLtM _).mpr (lowerNonzero h.1)

theorem rootOutsideValidPRA (p : PR 3) (t : ParameterFreeReaders.Term) (y : NTerm) :
    ClauseProof H[p,t] p [(relationLiteral (validPR p t) [y]).form false,(relationLiteral (outsidePR p t) [.num 1,y]).form false] := by
  apply historyAtomsModel p t [] [relationLiteral (validPR p t) [y],relationLiteral (outsidePR p t) [.num 1,y]]
  intro M _ _ ν hs
  have h:=(relOutsideM p t (.num 1) y ν).mp (hs _ (by simp))
  have hv:=(relValidM p t y ν).mp (hs _ (by simp))
  rw [numOneM] at h
  exact False.elim (h.2 (rootConeM hv))

theorem topPositivePRA (p : PR 3) (t : ParameterFreeReaders.Term) (y : NTerm) :
    ClauseProof H[p,t] p [.arith ltSymbol [.num 0,y] true,.arith 0 [y,.num 0] false] := by
  apply historyAtomsModel p t [⟨ltSymbol,[.num 0,y]⟩] [⟨0,[y,.num 0]⟩]
  intro M _ _ ν hs
  have h:=(histAtomM p t y (.num 0) ν).mp (hs ⟨0,[y,.num 0]⟩ (by simp))
  refine ⟨⟨ltSymbol,[.num 0,y]⟩,by simp,(ltAtomModel H[p,t] p (.num 0) y ν).mpr ?_⟩
  rw [modelNTermZero];exact (posLtM _).mpr (lowerNonzero h)

theorem rootConePRA (p : PR 3) (t : ParameterFreeReaders.Term) (y : NTerm) :
    ClauseProof H[p,t] p [(relationLiteral (conePR p t) [.num 1,y]).form true,(relationLiteral (validPR p t) [y]).form false] := by
  apply historyAtomsModel p t [relationLiteral (conePR p t) [.num 1,y]] [relationLiteral (validPR p t) [y]]
  intro M _ _ ν hs
  have hv:=(relValidM p t y ν).mp (hs _ (by simp))
  refine ⟨_,by simp,(relConeM p t (.num 1) y ν).mpr ?_⟩
  rw [numOneM];exact rootConeM hv

#print axioms padPositivePRA
#print axioms padValidPRA
#print axioms rootOutsideValidPRA
#print axioms rootConePRA
end ParameterFreeReaders.Buchholz.ID.Candidates
