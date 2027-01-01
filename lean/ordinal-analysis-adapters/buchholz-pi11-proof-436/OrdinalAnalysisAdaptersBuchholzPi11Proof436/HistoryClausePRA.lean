import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryAtomModel
import ParameterFreeReadersCoding.HistoryChildGood
import ParameterFreeReadersCoding.HistoryChildAccess
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel Aperture.PRA.ParameterFreeHistoryModel
open ParameterFreeReaders.Numeric (augmentedHistoryPR configCode)
open ParameterFreeReaders.Numeric.HistoryCone (validPR reachPR childPR endpointPR firstLabelPR conePR branchPR outsidePR)
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relationLiteral graphLiteral Atom splitInputs endpointInputs)
attribute [local instance] Classical.propDecidable
local notation "H[" p "," t "]" => augmentedHistoryPR p t

theorem historyAtomsModel (p : PR 3) (t : ParameterFreeReaders.Term) (ps ns : List Atom)
    (law : ∀ (M : Type) [Ops M] [Model M] (ν : Nat→M),
      (∀ a∈ns,(praLiteral H[p,t] p (a.form true)).holds ν)→
      ∃ a∈ps,(praLiteral H[p,t] p (a.form true)).holds ν) :
    ClauseProof H[p,t] p (ps.map (fun a=>a.form true) ++ ns.map (fun a=>a.form false)) := by
  apply clauseProofOfModel
  · intro a ha
    rcases List.mem_append.mp ha with ha|ha <;> obtain ⟨q,hq,rfl⟩:=List.mem_map.mp ha <;> trivial
  · intro M _ _ ν
    by_cases h:∀ a∈ns,(praLiteral H[p,t] p (a.form true)).holds ν
    · obtain ⟨a,ha,hh⟩:=law M ν h
      exact ⟨a.form true,List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)),hh⟩
    · have hh : ∃ a∈ns,¬(praLiteral H[p,t] p (a.form true)).holds ν := by
        apply Classical.byContradiction;intro hn;apply h
        intro a ha;exact Classical.byContradiction (fun hf=>hn ⟨a,ha,hf⟩)
      obtain ⟨a,ha,hn⟩:=hh
      exact ⟨a.form false,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a,ha,rfl⟩)),hn⟩

theorem coneEqLowerPRA (p : PR 3) (t : ParameterFreeReaders.Term) (w z : NTerm) :
    ClauseProof H[p,t] p [.arith 0 [z,w] true,.arith eqSymbol [w,z] true,(relationLiteral (conePR p t) [w,z]).form false] := by
  apply historyAtomsModel p t [⟨0,[z,w]⟩,⟨eqSymbol,[w,z]⟩] [relationLiteral (conePR p t) [w,z]]
  intro M _ _ ν hs
  have hc:=(relConeM p t w z ν).mp (hs _ (by simp))
  by_cases he:(praNTerm w).val ν=(praNTerm z).val ν
  · exact ⟨⟨eqSymbol,[w,z]⟩,by simp,(eqAtomModel H[p,t] p w z ν).mpr he⟩
  · exact ⟨⟨0,[z,w]⟩,by simp,(histAtomM p t z w ν).mpr (coneLowerM hc (Ne.symm he))⟩

theorem branchConePRA (p : PR 3) (t : ParameterFreeReaders.Term) (h z j w : NTerm) :
    ClauseProof H[p,t] p [(relationLiteral (conePR p t) [w,z]).form true,
      (relationLiteral (branchPR p t) [h,z,j]).form false,(graphLiteral childPR [h,j] w).form false] := by
  apply historyAtomsModel p t [relationLiteral (conePR p t) [w,z]] [relationLiteral (branchPR p t) [h,z,j],graphLiteral childPR [h,j] w]
  intro M _ _ ν hs
  have hb:=(relBranchM p t h z j ν).mp (hs _ (by simp))
  have hg:=(graphChildM p t h j w ν).mp (hs _ (by simp))
  exact ⟨_,by simp,(relConeM p t w z ν).mpr (by rw [hg];exact hb)⟩

theorem branchValidPRA (p : PR 3) (t : ParameterFreeReaders.Term) (h z j w : NTerm) :
    ClauseProof H[p,t] p [(relationLiteral (validPR p t) [w]).form true,
      (relationLiteral (branchPR p t) [h,z,j]).form false,(graphLiteral childPR [h,j] w).form false] := by
  apply historyAtomsModel p t [relationLiteral (validPR p t) [w]] [relationLiteral (branchPR p t) [h,z,j],graphLiteral childPR [h,j] w]
  intro M _ _ ν hs
  have hb:=(relBranchM p t h z j ν).mp (hs _ (by simp))
  have hg:=(graphChildM p t h j w ν).mp (hs _ (by simp))
  exact ⟨_,by simp,(relValidM p t w ν).mpr (by rw [hg];exact hb.1)⟩

theorem endpointReachPRA (p : PR 3) (t : ParameterFreeReaders.Term) (h c i w d : NTerm) :
    ClauseProof H[p,t] p ((relationLiteral (reachPR p t) [w,d]).form true ::
      (endpointInputs p t h c i w d).map (fun a=>a.form false)) := by
  apply historyAtomsModel p t [relationLiteral (reachPR p t) [w,d]] (endpointInputs p t h c i w d)
  intro M _ _ ν hs
  have hv:=(relValidM p t w ν).mp (hs _ (by simp [endpointInputs]))
  have he:=(graphEndpointM p t w d ν).mp (hs _ (by simp [endpointInputs]))
  exact ⟨_,by simp,(relReachM p t w d ν).mpr (by rw [he];exact endpointReachM hv)⟩

theorem endpointStepPRA (p : PR 3) (t : ParameterFreeReaders.Term) (h c i w d : NTerm) :
    ClauseProof H[p,t] p (Formula.arith stepSymbol [d,c,i] true ::
      (endpointInputs p t h c i w d).map (fun a=>a.form false)) := by
  apply historyAtomsModel p t [⟨stepSymbol,[d,c,i]⟩] (endpointInputs p t h c i w d)
  intro M _ _ ν hs
  have hr:=(relReachM p t h c ν).mp (hs _ (by simp [endpointInputs]))
  have hg:=(graphChildM p t h i w ν).mp (hs _ (by simp [endpointInputs]))
  have hv:=(relValidM p t w ν).mp (hs _ (by simp [endpointInputs]))
  have he:=(graphEndpointM p t w d ν).mp (hs _ (by simp [endpointInputs]))
  rw [hg] at hv he
  have hj := (endpointReachM hv).2
  rw [←he,childStepM hr] at hj
  exact ⟨⟨stepSymbol,[d,c,i]⟩,by simp,(stepAtomM H[p,t] p d c i ν).mpr hj⟩

theorem splitInputsModel (p : PR 3) (t : ParameterFreeReaders.Term) (h i w z j : NTerm)
    {M : Type} [Ops M] [Model M] (ν : Nat→M)
    (hs : ∀ a∈splitInputs p t h i w z j,(praLiteral H[p,t] p (a.form true)).holds ν) :
    outsideM p t ((praNTerm h).val ν) ((praNTerm z).val ν) ∨
      (branchM p t ((praNTerm h).val ν) ((praNTerm z).val ν) ((praNTerm j).val ν) ∧ ((praNTerm j).val ν)<ₚ ((praNTerm i).val ν)) := by
  have hh:=(relValidM p t h ν).mp (hs _ (by simp [splitInputs]))
  have hw:=(relValidM p t w ν).mp (hs _ (by simp [splitInputs]))
  have hg:=(graphChildM p t h i w ν).mp (hs _ (by simp [splitInputs]))
  have ho:=(relOutsideM p t w z ν).mp (hs _ (by simp [splitInputs]))
  have hj:=(graphLabelM p t h z j ν).mp (hs _ (by simp [splitInputs]))
  rw [hg] at hw ho
  rw [hj];exact childOutsideSplitM hh hw ho

theorem splitLtPRA (p : PR 3) (t : ParameterFreeReaders.Term) (h i w z j : NTerm) :
    ClauseProof H[p,t] p ((relationLiteral (outsidePR p t) [h,z]).form true ::
      Formula.arith ltSymbol [j,i] true :: (splitInputs p t h i w z j).map (fun a=>a.form false)) := by
  apply historyAtomsModel p t [relationLiteral (outsidePR p t) [h,z],⟨ltSymbol,[j,i]⟩] (splitInputs p t h i w z j)
  intro M _ _ ν hs
  rcases splitInputsModel p t h i w z j ν hs with ho|hb
  · exact ⟨_,by simp,(relOutsideM p t h z ν).mpr ho⟩
  · exact ⟨⟨ltSymbol,[j,i]⟩,by simp,(ltAtomModel H[p,t] p j i ν).mpr hb.2⟩

theorem splitBranchPRA (p : PR 3) (t : ParameterFreeReaders.Term) (h i w z j : NTerm) :
    ClauseProof H[p,t] p ((relationLiteral (outsidePR p t) [h,z]).form true ::
      (relationLiteral (branchPR p t) [h,z,j]).form true :: (splitInputs p t h i w z j).map (fun a=>a.form false)) := by
  apply historyAtomsModel p t [relationLiteral (outsidePR p t) [h,z],relationLiteral (branchPR p t) [h,z,j]] (splitInputs p t h i w z j)
  intro M _ _ ν hs
  rcases splitInputsModel p t h i w z j ν hs with ho|hb
  · exact ⟨_,by simp,(relOutsideM p t h z ν).mpr ho⟩
  · exact ⟨_,by simp,(relBranchM p t h z j ν).mpr hb.1⟩

theorem parentSplitPRA (p : PR 3) (t : ParameterFreeReaders.Term) (h z j : NTerm) :
    ClauseProof H[p,t] p [(relationLiteral (outsidePR p t) [h,z]).form true,
      (relationLiteral (branchPR p t) [h,z,j]).form true,.arith 0 [z,h] false,(graphLiteral firstLabelPR [h,z] j).form false] := by
  apply historyAtomsModel p t [relationLiteral (outsidePR p t) [h,z],relationLiteral (branchPR p t) [h,z,j]]
    [⟨0,[z,h]⟩,graphLiteral firstLabelPR [h,z] j]
  intro M _ _ ν hs
  have hl:=(histAtomM p t z h ν).mp (hs ⟨0,[z,h]⟩ (by simp))
  have hj:=(graphLabelM p t h z j ν).mp (hs _ (by simp))
  by_cases hc:coneM p t ((praNTerm h).val ν) ((praNTerm z).val ν)
  · have hn:((praNTerm z).val ν)≠((praNTerm h).val ν) := fun e=>lowerIrreflM _ (e ▸ hl)
    exact ⟨_,by simp,(relBranchM p t h z j ν).mpr (by rw [hj];exact coneSplitM hc hn)⟩
  · exact ⟨_,by simp,(relOutsideM p t h z ν).mpr ⟨hl,hc⟩⟩

theorem reachValidPRA (p : PR 3) (t : ParameterFreeReaders.Term) (h c : NTerm) :
    ClauseProof H[p,t] p [(relationLiteral (validPR p t) [h]).form true,(relationLiteral (reachPR p t) [h,c]).form false] := by
  apply historyAtomsModel p t [relationLiteral (validPR p t) [h]] [relationLiteral (reachPR p t) [h,c]]
  intro M _ _ ν hs
  exact ⟨_,by simp,(relValidM p t h ν).mpr (reachValidM ((relReachM p t h c ν).mp (hs _ (by simp))))⟩

theorem initialReachPRA (p : PR 3) (t : ParameterFreeReaders.Term) :
    ClauseProof H[p,t] p [(relationLiteral (reachPR p t) [.num 1,.num (configCode (.eval t [] .done))]).form true] := by
  apply historyAtomsModel p t [relationLiteral (reachPR p t) [.num 1,.num (configCode (.eval t [] .done))]] []
  intro M _ _ ν _
  refine ⟨relationLiteral (reachPR p t) [.num 1,.num (configCode (.eval t [] .done))],by simp,(relReachM p t _ _ ν).mpr ?_⟩
  rw [numeralTermM,numeralTermM,numeralLitM,numeralLitM]
  exact rootReachM p t

#print axioms coneEqLowerPRA
#print axioms endpointStepPRA
#print axioms splitLtPRA
#print axioms initialReachPRA
end ParameterFreeReaders.Buchholz.ID.Candidates
