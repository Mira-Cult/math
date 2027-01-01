import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.IteratedNumericHost
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GCourseViewSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IndexViewBits
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.OmegaTypedSeedSemantics
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz.GeneralNumeric
open ParameterFreeReaders.Buchholz (code)
open Abstract
open Ordinal

noncomputable def priorHost (n : Nat) : NumericHost (iteratePrograms n).prepend :=
  (hostIteration n).prepend (by rw [iterationBottom]; decide)

theorem priorPositive (n : Nat) : 0<(priorHost n).height := by
  unfold priorHost
  rw [NumericHost.prependHeight]
  exact zero_lt_one.trans_le le_self_add

noncomputable def orbitCover : Nat→Nat→Nat→Nat
  | 0=>omegaQ
  | n+1=>collapseCover (priorHost n).tags (prependCover (orbitCover n))

theorem orbitCoverStrict (n : Nat) : HasTagCover (hostIteration n).tags (orbitCover n) := by
  induction n with
  | zero=>exact omegaQStrict
  | succ n ih=>
    have hb : (hostIteration n).index.bottom=1:=by rw [(hostIteration n).bottomEq,iterationBottom]
    exact collapseCoverStrict (priorHost n).tags (priorHost n).encoding (priorHost n).immediate
      (priorHost n).greatest (prependCover (orbitCover n))
      (prependCoverStrict (hostIteration n).tags (hostIteration n).encoding hb (orbitCover n) ih)

theorem orbitBits (n : Nat) : IndexViewBits (hostIteration n).presentation := by
  cases n with
  | zero=>exact omegaIndexBits
  | succ n=>exact collapseIndexBits (priorHost n).encoding (priorHost n).presentation

theorem priorBeforeWF (n : Nat) : WellFounded (@beforeTag (priorHost n).index) := (priorHost n).wo.wf

theorem priorCountableWF (n : Nat) : WellFounded (@countableBefore (priorHost n).index) := by
  let f : CountablePosition (priorHost n).index → Tags (hostIteration (n+1)).index :=
    fun a=>⟨code a.val+1,collapseCodeValid a.val a.property.1 a.property.2⟩
  apply (InvImage.wf f (hostIteration (n+1)).wo.wf).mono
  intro a b h
  change (collapseIndex (priorHost n).index).before (code a.val+1) (code b.val+1)=true
  rw [collapseCodeBefore]
  exact h

#print axioms orbitCoverStrict
#print axioms orbitBits
#print axioms priorCountableWF
end NativeLongAsk.IterativeCollapseTerms
