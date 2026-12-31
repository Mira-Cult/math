import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNodeHighRaw
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawSelectedLAddition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def diagonalStep (f b : Term) : Term := .lam W (.app (.app (f.ren (·+1)) (.var 0)) (b.ren (·+1)))
def diagonalIter (i f b z : Term) : Term := .app (.app (.spec i W) (diagonalStep f b)) z

theorem diagonalStepSilent (f b w : Term) (h : Value w) : Silent (.app (diagonalStep f b) w) (.app (.app f w) b) := by
  have e:=silentBeta W (.app (.app (f.ren (·+1)) (.var 0)) (b.ren (·+1))) h
  have eq : (Term.app (.app (f.ren (·+1)) (.var 0)) (b.ren (·+1))).plug w = .app (.app f w) b := by
    unfold Term.plug; simp only [Term.sub,termSubRen,termSubId]
  rw [eq] at e
  exact e

namespace Abstract
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g) [DecidableEq I] [DecidableRel lt]

/-- The actual finite diagonal iteration at W. Every intermediate
value is normalized and represented at its own class, even when the
final requested class is much smaller. -/
theorem diagonalIterationRep {b : I} (seq : Nat→ClassTree wf b) (f bk z i : Term) (n : Nat) (hi : NumRep n i)
    (hz : SGlobal wf sys b (seq 0) z)
    (step : ∀ n w,SGlobal wf sys b (seq n) w→SGlobal wf sys b (seq (n+1)) (.app (.app f w) bk)) :
    SGlobal wf sys b (seq n) (diagonalIter i f bk z) := by
  obtain ⟨zv,ze,zval,zr⟩ := (sglobalEq wf sys b _ _).mp hz
  have it : ∀ n,∃ v,ValueIteration (diagonalStep f bk) n zv v ∧ SGlobal wf sys b (seq n) v ∧ Value v := by
    intro n; induction n with
    | zero => exact ⟨zv,.zero _ zval,(sglobalEq wf sys b _ _).mpr ⟨zv,.refl _,zval,zr⟩,zval⟩
    | succ n ih =>
      obtain ⟨v,iv,rv,hv⟩:=ih
      obtain ⟨w,e,hw,rw⟩:=(sglobalEq wf sys b _ _).mp (step n v rv)
      exact ⟨w,.succ iv (silentTrans (diagonalStepSilent f bk v hv) e) hw,
        (sglobalEq wf sys b _ _).mpr ⟨w,.refl _,hw,rw⟩,hw⟩
  obtain ⟨v,hv,rv,hval⟩:=it n
  exact sglobalPrefix wf sys b _ (numEliminateTerms hi W (.refl _) (.lam _ _) ze zval hv) rv

/-- A diagonal whose abstract recurrence is the collapse at its own
high index. Its operation consumes only W representatives of that
class and returns the represented requested coordinate via the folded
child hypothesis. -/
theorem collapsedDiagonalRep {b : I} (t : ClassTree wf b→ClassTree wf b) (f z : Term)
    (oneRep : SGlobal wf sys b (ClassTree.one wf b) z)
    (stepRep : ∀ u w,SGlobal wf sys b u w→SGlobal wf sys b (t u) (.app (.app f w) (numeral (sys.label b))))
    (i : Term) (n : Nat) (hi : NumRep n i) :
    SGlobal wf sys b (Nat.rec (ClassTree.one wf b) (fun _ x=>t x) n) (diagonalIter i f (numeral (sys.label b)) z) :=
  diagonalIterationRep wf sys (Nat.rec (ClassTree.one wf b) (fun _ x=>t x)) f (numeral (sys.label b)) z i n hi oneRep
    (fun _n w h=>stepRep _ w h)

#print axioms diagonalIterationRep
#print axioms collapsedDiagonalRep
end Abstract
end NativeLongAsk.IterativeCollapseTerms
