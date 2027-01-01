import OrdinalAnalysisAdaptersPAClockReflection436.StackRankModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Same literal stack transition on an arbitrary initial state, without
requiring canonical diagonal initialization. -/
def runStatePR : PR 2 := .recN (.proj 0) (one movePR (.proj 0))
def runState (t s:M):M:=at2 runStatePR t s
theorem runStateZero (s:M):runState Z s=s := by
  unfold runState at2 runStatePR
  rw [Equations.recZ,Equations.proj];rfl
theorem runStateSucc (t s:M):runState (S t) s=at1 movePR (runState t s) := by
  unfold runState at2 runStatePR
  rw [Equations.recS,oneE,Equations.proj];rfl
theorem runStateDiagonal (t n:M):runState t (at1 startPR n)=at2 runPR t n := by
  apply Model.induction (fun t=>runState t (at1 startPR n)=at2 runPR t n) (by unfold runState;pra_matrix)
  · rw [runStateZero,runModelZero]
  · intro i ih;rw [runStateSucc,runModelSucc,ih]

def withTail (s r:M):M:=pairN (appendM (F s) r) (G s)
theorem withTailPair (w x r:M):withTail (pairN w x) r=pairN (appendM w r) x := by
  unfold withTail;rw [fstPair,sndPair]
theorem appendCopies (n a u r:M):appendM (copiesM n a u) r=copiesM n a (appendM u r) := by
  apply Model.induction (fun n=>appendM (copiesM n a u) r=copiesM n a (appendM u r)) (by unfold appendM copiesM;pra_matrix)
  · rw [copiesZero,copiesZero]
  · intro i ih;rw [copiesSucc,appendCons,ih,copiesSucc]
theorem moveWithTail (s r:M)(h:F s≠Z):at1 movePR (withTail s r)=withTail (at1 movePR s) r := by
  obtain ⟨a,u,hu⟩:=(splitWord (F s)).resolve_left h
  have h':s=pairN (consN a u) (G s):=by rw [←hu];exact (decodePair s).symm
  rw [h',withTailPair,appendCons,moveConsModel,moveConsModel]
  by_cases az:a=Z
  · rw [ite_eq_left az,ite_eq_left az,withTailPair]
  · rw [ite_eq_right az,ite_eq_right az]
    by_cases su:succM a (G s)=Z
    · rw [ite_eq_left su,ite_eq_left su,withTailPair,appendCons]
    · rw [ite_eq_right su,ite_eq_right su,withTailPair,appendCopies]
theorem stillLivePrior (i s:M)(h:F (runState (S i) s)≠Z):F (runState i s)≠Z := by
  intro e
  rw [runStateSucc,moveEmptyModel _ e,e] at h
  exact h rfl
theorem runStateTail (t s r:M)(h:F (runState t s)≠Z):
    runState t (withTail s r)=withTail (runState t s) r := by
  apply Model.induction (fun t=>F (runState t s)≠Z → runState t (withTail s r)=withTail (runState t s) r)
    (by unfold runState withTail;pra_matrix) ?_ ?_ t h
  · intro _;rw [runStateZero,runStateZero]
  · intro i ih live
    have hp:=stillLivePrior i s live
    rw [runStateSucc,ih hp,moveWithTail _ _ hp,←runStateSucc]
theorem appendNonempty (u r:M)(h:u≠Z):appendM u r≠Z := by
  obtain ⟨a,b,e⟩:=(splitWord u).resolve_left h
  rw [e,appendCons];exact Equations.nz _
/-- A terminal finite run of the actual stack gives a bounded terminal
run of its initial prefix. This works inside every PRA model, including
nonstandard run lengths. -/
theorem prefixHalts (t s r:M)(h:F (runState t (withTail s r))=Z):F (runState t s)=Z := by
  by_contra live
  rw [runStateTail t s r live,withTail,fstPair] at h
  exact appendNonempty _ _ live h
#print axioms runStateDiagonal
#print axioms moveWithTail
#print axioms prefixHalts
end Aperture.PRA.LiteralDiagonal.Model
