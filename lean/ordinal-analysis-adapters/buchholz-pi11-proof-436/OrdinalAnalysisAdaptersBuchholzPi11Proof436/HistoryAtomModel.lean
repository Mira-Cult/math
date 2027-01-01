import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryConeLawsModel
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeAtomModel
import ParameterFreeReadersCoding.HistoryArithmetic
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel Aperture.PRA.ParameterFreeHistoryModel
open ParameterFreeReaders.Numeric (augmentedHistoryPR)
open ParameterFreeReaders.Numeric.HistoryCone (validPR reachPR childPR endpointPR firstLabelPR conePR branchPR outsidePR)
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relationLiteral graphLiteral Atom)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
local notation "H[" p "," t "]" => augmentedHistoryPR p t

theorem graphLiteral1M (history : PR 2) (op : PR 3) (f : PR 1) (a y : NTerm) (ν : Nat→M) :
    (praLiteral history op ((graphLiteral f [a] y).form true)).holds ν ↔ ((praNTerm y).val ν)=at1 f ((praNTerm a).val ν) := by
  change (praLiteral history op (graphAtom f [a] y)).holds ν ↔ _
  rw [graphAtomModel history op f [a] rfl y ν,modelValuationCons]
  have e : modelValuation [] ν 0=Fin.elim0 := by funext i;exact i.elim0
  rw [e];rfl

theorem graphLiteral2M (history : PR 2) (op : PR 3) (f : PR 2) (a b y : NTerm) (ν : Nat→M) :
    (praLiteral history op ((graphLiteral f [a,b] y).form true)).holds ν ↔ ((praNTerm y).val ν)=at2 f ((praNTerm a).val ν) ((praNTerm b).val ν) := by
  change (praLiteral history op (graphAtom f [a,b] y)).holds ν ↔ _
  rw [graphAtomModel history op f [a,b] rfl y ν,modelValuationCons,modelValuationCons]
  have e : modelValuation [] ν 0=Fin.elim0 := by funext i;exact i.elim0
  rw [e];rfl

theorem graphLiteral3M (history : PR 2) (op : PR 3) (f : PR 3) (a b c y : NTerm) (ν : Nat→M) :
    (praLiteral history op ((graphLiteral f [a,b,c] y).form true)).holds ν ↔
      ((praNTerm y).val ν)=eval f (push ((praNTerm a).val ν) (push ((praNTerm b).val ν) (push ((praNTerm c).val ν) Fin.elim0))) := by
  change (praLiteral history op (graphAtom f [a,b,c] y)).holds ν ↔ _
  rw [graphAtomModel history op f [a,b,c] rfl y ν,modelValuationCons,modelValuationCons,modelValuationCons]
  have e : modelValuation [] ν 0=Fin.elim0 := by funext i;exact i.elim0
  rw [e]

theorem numOneM (ν : Nat→M) : ((praNTerm (.num 1)).val ν)=S Z := by rw [numeralTermM];rfl

theorem relValidM (p : PR 3) (t : ParameterFreeReaders.Term) (h : NTerm) (ν : Nat→M) :
    (praLiteral H[p,t] p ((relationLiteral (validPR p t) [h]).form true)).holds ν ↔ validM p t ((praNTerm h).val ν) := by
  unfold relationLiteral
  rw [graphLiteral1M,numOneM,validEval]
  by_cases hh:validM p t ((praNTerm h).val ν) <;> simp [hh,Equations.nz]

theorem relReachM (p : PR 3) (t : ParameterFreeReaders.Term) (h c : NTerm) (ν : Nat→M) :
    (praLiteral H[p,t] p ((relationLiteral (reachPR p t) [h,c]).form true)).holds ν ↔ reachM p t ((praNTerm h).val ν) ((praNTerm c).val ν) := by
  unfold relationLiteral
  rw [graphLiteral2M,numOneM,reachEval]
  by_cases hh:reachM p t ((praNTerm h).val ν) ((praNTerm c).val ν) <;> simp [hh,Equations.nz]

theorem relConeM (p : PR 3) (t : ParameterFreeReaders.Term) (h z : NTerm) (ν : Nat→M) :
    (praLiteral H[p,t] p ((relationLiteral (conePR p t) [h,z]).form true)).holds ν ↔ coneM p t ((praNTerm h).val ν) ((praNTerm z).val ν) := by
  unfold relationLiteral
  rw [graphLiteral2M,numOneM,coneEval]
  by_cases hh:coneM p t ((praNTerm h).val ν) ((praNTerm z).val ν) <;> simp [hh,Equations.nz]

theorem relOutsideM (p : PR 3) (t : ParameterFreeReaders.Term) (h z : NTerm) (ν : Nat→M) :
    (praLiteral H[p,t] p ((relationLiteral (outsidePR p t) [h,z]).form true)).holds ν ↔ outsideM p t ((praNTerm h).val ν) ((praNTerm z).val ν) := by
  unfold relationLiteral
  rw [graphLiteral2M,numOneM,outsideEval]
  by_cases hh:outsideM p t ((praNTerm h).val ν) ((praNTerm z).val ν) <;> simp [hh,Equations.nz]

theorem relBranchM (p : PR 3) (t : ParameterFreeReaders.Term) (h z i : NTerm) (ν : Nat→M) :
    (praLiteral H[p,t] p ((relationLiteral (branchPR p t) [h,z,i]).form true)).holds ν ↔ branchM p t ((praNTerm h).val ν) ((praNTerm z).val ν) ((praNTerm i).val ν) := by
  unfold relationLiteral
  rw [graphLiteral3M,numOneM,branchEval]
  by_cases hh:branchM p t ((praNTerm h).val ν) ((praNTerm z).val ν) ((praNTerm i).val ν) <;> simp [hh,Equations.nz]

theorem graphChildM (p : PR 3) (t : ParameterFreeReaders.Term) (h i w : NTerm) (ν : Nat→M) :
    (praLiteral H[p,t] p ((graphLiteral childPR [h,i] w).form true)).holds ν ↔ ((praNTerm w).val ν)=childM ((praNTerm h).val ν) ((praNTerm i).val ν) := by rw [graphLiteral2M,childEval]

theorem graphEndpointM (p : PR 3) (t : ParameterFreeReaders.Term) (h c : NTerm) (ν : Nat→M) :
    (praLiteral H[p,t] p ((graphLiteral (endpointPR p t) [h] c).form true)).holds ν ↔ ((praNTerm c).val ν)=at1 (endpointPR p t) ((praNTerm h).val ν) := graphLiteral1M _ _ _ _ _ _

theorem graphLabelM (p : PR 3) (t : ParameterFreeReaders.Term) (h z i : NTerm) (ν : Nat→M) :
    (praLiteral H[p,t] p ((graphLiteral firstLabelPR [h,z] i).form true)).holds ν ↔ ((praNTerm i).val ν)=at2 firstLabelPR ((praNTerm h).val ν) ((praNTerm z).val ν) := graphLiteral2M _ _ _ _ _ _ _

theorem histAtomM (p : PR 3) (t : ParameterFreeReaders.Term) (y x : NTerm) (ν : Nat→M) :
    (praLiteral H[p,t] p (.arith 0 [y,x] true)).holds ν ↔ lowerM p t ((praNTerm y).val ν) ((praNTerm x).val ν) := by
  unfold praLiteral praArithAtom lowerM
  simp only [ite_true,Aperture.PRA.Object.Fm.holds,Aperture.PRA.Object.Tm.valSucc,Aperture.PRA.Object.Tm.valZero]
  change eval (runtimeExtraPR H[p,t] p 0 2) _ = Aperture.PRA.O ↔ _
  change eval (Aperture.Code.two H[p,t] (.proj 0) (.proj 1)) _ = Aperture.PRA.O ↔ _
  rw [twoE,Equations.proj,Equations.proj]
  rfl

theorem posLtM (y : M) : Z<ₚ y ↔ y≠Z := by
  constructor
  · exact fun h=>Ne.symm (ltNe h)
  · intro h;rw [←pos h];exact leSucc (leZ _)

omit [Model M] in
theorem numeralLitM (k : Nat) : (modelNumeral k : M)=lit k := by induction k with
  | zero=>rfl
  | succ k ih=>exact congrArg S ih

#print axioms relValidM
#print axioms relBranchM
#print axioms histAtomM
end ParameterFreeReaders.Buchholz.ID.Candidates
