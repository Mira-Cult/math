import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualTypedOrbit
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PureGSubstitution
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ClosedPureTerms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open NativeLongAsk.ParametricPR.Typed
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt NativeQuery.NativeSelectedSemantics

/-- One fixed pure grade-zero term taking a Church numeral and returning
the corresponding actual iterated G index. No meta-level proof search
or ordinal rank test occurs in this term. -/
def typedGOrbitProgram : Tm 0 [] [] (.arr CN IndexTy) :=
  Tm.lam (cnGraded _ _) (cnIter (Tm.var 0 rfl (cnGraded _ _)) (indexTyG _ _)
    (pureGCourseClosed.weak CN) (omegaTypedSeed.weak CN))

theorem typedGOrbitTerm :
    typedGOrbitProgram.term=.lam CN (.app (.app (.spec (.var 0) IndexTy) pureGCourseClosed.term) omegaTypedSeed.term) := by
  unfold typedGOrbitProgram
  simp only [Tm.lam,cnIterTerm,Tm.var,Tm.weak,Tm.rename,closedTmRen]

theorem actualOrbitIteration (n : Nat) :
    ValueIteration pureGCourseClosed.term n omegaTypedSeed.term (typedOrbitTerm n).term := by
  induction n with
  | zero=>exact .zero _ (typedOrbitValue 0)
  | succ n ih=>exact .succ ih (pureGCourseBeta (typedOrbitTerm n) (typedOrbitValue n)) (typedOrbitValue (n+1))

theorem typedGOrbitRun (n : Nat) (k : Term) (hk : NumRep n k) :
    Silent (.app typedGOrbitProgram.term k) (typedOrbitTerm n).term := by
  obtain ⟨v,ev,hv⟩:=hk
  rw [typedGOrbitTerm]
  refine silentTrans (silentAppR ev (.lam _ _)) ?_
  have e:=silentBeta CN (.app (.app (.spec (.var 0) IndexTy) pureGCourseClosed.term) omegaTypedSeed.term) hv.1
  unfold Term.plug at e
  simp only [Term.sub,closedTmSub] at e
  refine silentTrans e ?_
  exact numEliminate ⟨v,.refl _,hv⟩ IndexTy (.lam _ _) (typedOrbitValue 0) (actualOrbitIteration n)

theorem typedGOrbitCalibrated (n : Nat) (k : Term) (hk : NumRep n k) :
    ∃ x : Tm 0 [] [] IndexTy, Silent (.app typedGOrbitProgram.term k) x.term ∧ Value x.term ∧
      IndexViewRep (hostIteration n).tags (hostIteration n).presentation (orbitCover n) (IndexView.unpack x) :=
  ⟨typedOrbitTerm n,typedGOrbitRun n k hk,typedOrbitValue n,actualTypedOrbitRep n⟩

#print axioms typedGOrbitProgram
#print axioms typedGOrbitRun
#print axioms typedGOrbitCalibrated
end NativeLongAsk.IterativeCollapseTerms
