import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalInductionValid
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalArithmeticLeaves
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSigmaSource
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2
open L2Logic.ACA0 (AxCertificate)

theorem indShapeEq (x : Nat) (p : Form) : indFullShape p=shape (inductionAx x p) := by
  simp [inductionAx,shape,shapeSub0]

theorem indMatrixSource (p : Form) (x : Nat) (e : DEnvS)
    (s0 : SafeSubst0 x .zero p) (ss : SafeSubst0 x (.succ (.var x)) p) :
    Matrix.Equivalent (indShapeEq x p) (indMatrix (p:=p) e x) (holds e (inductionAx x p)) := by
  have zero := functionalSub0 p x .zero s0 e
  have succ (i : Nat) := functionalSub0 p x (.succ (.var x)) ss (e.withNum x i)
  have succExact (i : Nat) : Matrix.Equivalent (shapeSub0 p x (.succ (.var x))).symm
      (holds (e.withNum x (i+1)) p) (holds (e.withNum x i) (p.subst0 x (.succ (.var x)))) := by
    have h:=succ i
    have ev : (PALogic.Spec.PA.Term.succ (.var x)).eval (e.withNum x i).num=i+1:=by simp [PALogic.Spec.PA.Term.eval,DEnvS.withNum]
    rw [ev,DEnvS.numIdem] at h
    exact h
  have step : Matrix.Equivalent
      (show indStepShape p=shape (.all0 x (.imp p (p.subst0 x (.succ (.var x))))) by simp [shape,shapeSub0])
      (forallMatrix .nat (fun i=>impMatrix (holds (e.withNum x i) p) (holds (e.withNum x (i+1)) p)))
      (holds e (.all0 x (.imp p (p.subst0 x (.succ (.var x)))))) := by
    rw [holdsAll0]
    exact Matrix.Equivalent.all .nat
      (P:=fun i=>impMatrix (holds (e.withNum x i) p) (holds (e.withNum x (i+1)) p))
      (Q:=fun i=>holds (e.withNum x i) (.imp p (p.subst0 x (.succ (.var x)))))
      (show implShape (shape p) (shape p)=shape (.imp p (p.subst0 x (.succ (.var x)))) by simp [shape,shapeSub0])
      (fun i=>Matrix.Equivalent.imp rfl _ (Matrix.Equivalent.refl (fun _ _=>Iff.rfl)) (succExact i))
  have goal : Matrix.Equivalent
      (show indGoalShape p=shape (.all0 x p) from rfl)
      (forallMatrix .nat (fun i=>holds (e.withNum x i) p)) (holds e (.all0 x p)) := by
    rw [holdsAll0]
    exact Matrix.Equivalent.refl (fun _ _=>Iff.rfl)
  exact Matrix.Equivalent.imp (shapeSub0 p x .zero).symm _
    zero (Matrix.Equivalent.imp _ _ step goal)

def actualInductionCompiler : InductionCompiler := fun Γ e x p _ h =>
  let d:=sigmaBridge p (.nat::Γ) (body0 e x) h
  SequentCode.closed ((indWitness d).retype (congrArg Shape.witness (indShapeEq x p)))

theorem actualInductionSound : InductionSound actualInductionCompiler := by
  intro Γ e x p v a
  unfold actualInductionCompiler
  apply SequentCode.closedValid
  intro f ρ y
  let d:=sigmaBridge p (.nat::Γ) (body0 e x) a
  let H:=indShapeEq x p
  let old:=y.retype (congrArg Shape.counter H.symm)
  have hh:=indWitnessValid d e x (sigmaBridge_valid p (.nat::Γ) (body0 e x) a) f ρ old
  have post:=(indMatrixSource p x (e.den f ρ) v.1.2 v.2 _ _).mp hh
  have round : old.retype (congrArg Shape.counter H)=y:=retypeRoundtrip _ _ _
  change holds (e.den f ρ) (inductionAx x p)
    (((indWitness d).retype (congrArg Shape.witness H)).den f ρ) y
  rw [Pack.retype_den]
  exact Eq.mp (congrArg (fun c=>holds (e.den f ρ) (inductionAx x p)
    (((indWitness d).den f ρ).retype (congrArg Shape.witness H)) c) round) post

#print axioms indMatrixSource
#print axioms actualInductionCompiler
#print axioms actualInductionSound
end Ground.Elementary.Functional
