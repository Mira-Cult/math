import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseRecWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PRRepresentation PALogic.PRRepresentation.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
structure RecCtx (n:Nat) where
  ts:Fin (n+1)→Term
  out:Term
namespace RecCtx
variable {n:Nat}
def lo (X:RecCtx n):Nat:=bound X.ts X.out
def v (X:RecCtx n)(j:Nat):Term:=.var (X.lo+j)
def N (X:RecCtx n):Term:=X.ts 0
def rest (X:RecCtx n)(i:Fin n):Term:=X.ts i.succ
def stepArgs (X:RecCtx n):Fin (n+2)→Term:=Fin.cases (X.v 3) (Fin.cases (X.v 2) X.rest)
theorem freshArg (X:RecCtx n)(j:Nat)(i:Fin (n+1)):X.lo+j∉(X.ts i).vars:=by
  intro h;have z:=boundArg X.ts X.out i _ h;change X.lo+j<X.lo at z;omega
theorem freshOut (X:RecCtx n)(j:Nat):X.lo+j∉X.out.vars:=by
  intro h;have z:=boundOut X.ts X.out _ h;change X.lo+j<X.lo at z;omega
theorem not11 (X:RecCtx n)(j:Nat):11∉(X.v j).vars:=by
  have h:=boundEleven X.ts X.out
  simp [v,Term.vars];change 11<X.lo at h;omega
theorem Nput (X:RecCtx n)(j:Nat)(u e:M):val X.N (put (X.lo+j) u e)=val X.N e:=valPutFresh _ _ _ _ (X.freshArg j 0)
theorem restPut (X:RecCtx n)(j:Nat)(u e:M)(i:Fin n):val (X.rest i) (put (X.lo+j) u e)=val (X.rest i) e:=valPutFresh _ _ _ _ (X.freshArg j i.succ)
theorem outPut (X:RecCtx n)(j:Nat)(u e:M):val X.out (put (X.lo+j) u e)=val X.out e:=valPutFresh _ _ _ _ (X.freshOut j)
theorem varPutSame (X:RecCtx n)(j:Nat)(u e:M):val (X.v j) (put (X.lo+j) u e)=u:=valPutSame _ _ _
theorem varPutOther (X:RecCtx n)(j k:Nat)(u e:M)(ne:j≠k):val (X.v j) (put (X.lo+k) u e)=val (X.v j) e:=by
  apply valPutFresh
  intro h;apply ne
  simp [v,Term.vars] at h;omega
theorem stepArgsValue (X:RecCtx n)(e:M):(fun j=>val (X.stepArgs j) e)=push (val (X.v 3) e) (push (val (X.v 2) e) (fun i=>val (X.rest i) e)):=by
  funext j;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun i=>?_) j) j <;> rfl
end RecCtx
variable {n:Nat}(X:RecCtx n)

def initPlan (base:PR n)(B:GraphPlan base X.rest (X.v 3)):Plan true
    (.ex (X.lo+3) (.and (betaForm (X.v 0) (X.v 1) .zero (X.v 3)) (compile base X.rest (X.v 3)))):=
  exPlan (initBadPR base X.rest (X.v 0) (X.v 1))
    (andPlan (betaPlan (X.v 0) (X.v 1) .zero (X.v 3)) B.plan)
theorem initCorrect (base:PR n)(B:GraphPlan base X.rest (X.v 3)):(initPlan X base B).Correct:=by
  unfold initPlan
  apply exCorrect
  · exact andCorrect (betaPlanCorrect _ _ _ _ (X.not11 _) (X.not11 _) (by simp [Term.vars]) (X.not11 _)) B.correct
  · intro M _ _ e u h
    have h:=(initBadExact _ _ _ _ _).mp h
    apply (andBad _ _ _).mpr
    let E:=put (X.lo+3) u e
    by_cases eq:betaReadM (val (X.v 0) e) (val (X.v 1) e) Z=u
    · apply Or.inr
      apply B.wrong M E
      have rv:(fun i=>val (X.rest i) E)=(fun i=>val (X.rest i) e):=funext (X.restPut 3 u e)
      rw [rv,X.varPutSame 3 u e]
      exact fun z=>h (eq.trans z.symm)
    · apply Or.inl
      apply betaPlanBad
      rw [X.varPutOther 0 3 u e (by decide),X.varPutOther 1 3 u e (by decide),valZero,X.varPutSame 3 u e]
      exact eq

def moveInner (step:PR (n+2))(T:GraphPlan step X.stepArgs (X.v 4)):Plan true
    (.ex (X.lo+4)
      (.and (betaForm (X.v 0) (X.v 1) (X.v 2) (X.v 3))
        (.and (betaForm (X.v 0) (X.v 1) (.succ (X.v 2)) (X.v 4)) (compile step X.stepArgs (X.v 4))))) :=
  exPlan (stepGuardPR step X.rest (X.v 0) (X.v 1) (X.lo+2))
    (andPlan (betaPlan (X.v 0) (X.v 1) (X.v 2) (X.v 3))
      (andPlan (betaPlan (X.v 0) (X.v 1) (.succ (X.v 2)) (X.v 4)) T.plan))
theorem moveInnerCorrect (step:PR (n+2))(T:GraphPlan step X.stepArgs (X.v 4)):(moveInner X step T).Correct:=by
  unfold moveInner
  apply exCorrect
  · apply andCorrect (betaPlanCorrect _ _ _ _ (X.not11 _) (X.not11 _) (X.not11 _) (X.not11 _))
    exact andCorrect (betaPlanCorrect _ _ _ _ (X.not11 _) (X.not11 _) (by simpa [Term.vars] using X.not11 2) (X.not11 _)) T.correct
  · intro M _ _ e v h
    have h:=(stepGuardExact _ _ _ _ _ _).mp h
    let E:=put (X.lo+4) v e
    let u:=val (X.v 3) e
    let i:=val (X.v 2) e
    let b:=val (X.v 0) e
    let c:=val (X.v 1) e
    apply (andBad _ _ _).mpr
    by_cases eq:betaReadM b c i=u
    · apply Or.inr
      apply (andBad _ _ _).mpr
      by_cases ev:betaReadM b c (S i)=v
      · apply Or.inr
        apply T.wrong M E
        rw [X.stepArgsValue]
        have r:(fun j=>val (X.rest j) E)=(fun j=>val (X.rest j) e):=funext (X.restPut 4 v e)
        rw [r,X.varPutOther 3 4 v e (by decide),X.varPutOther 2 4 v e (by decide),X.varPutSame 4 v e]
        change eval step (push u (push i (fun j=>val (X.rest j) e)))≠v
        rw [←eq,←ev]
        exact h
      · apply Or.inl
        apply betaPlanBad
        rw [valSucc,X.varPutOther 0 4 v e (by decide),X.varPutOther 1 4 v e (by decide),X.varPutOther 2 4 v e (by decide),X.varPutSame 4 v e]
        exact ev
    · apply Or.inl
      apply betaPlanBad
      rw [X.varPutOther 0 4 v e (by decide),X.varPutOther 1 4 v e (by decide),X.varPutOther 2 4 v e (by decide),X.varPutOther 3 4 v e (by decide)]
      exact eq
def moveOuter (step:PR (n+2))(T:GraphPlan step X.stepArgs (X.v 4)):Plan true
    (.ex (X.lo+3) (.ex (X.lo+4)
      (.and (betaForm (X.v 0) (X.v 1) (X.v 2) (X.v 3))
        (.and (betaForm (X.v 0) (X.v 1) (.succ (X.v 2)) (X.v 4)) (compile step X.stepArgs (X.v 4)))))) :=
  exPlan (stepGuardPR step X.rest (X.v 0) (X.v 1) (X.lo+2)) (moveInner X step T)
theorem moveOuterCorrect (step:PR (n+2))(T:GraphPlan step X.stepArgs (X.v 4)):(moveOuter X step T).Correct:=by
  unfold moveOuter
  apply exCorrect _ _ (moveInnerCorrect _ _ _)
  intro M _ _ e u h
  change at1 (stepGuardPR step X.rest (X.v 0) (X.v 1) (X.lo+2)) (put (X.lo+3) u e)=O
  apply (stepGuardExact _ _ _ _ _ _).mpr
  have r:(fun j=>val (X.rest j) (put (X.lo+3) u e))=(fun j=>val (X.rest j) e):=funext (X.restPut 3 u e)
  rw [r]
  change eval step (push (betaReadM (val (X.v 0) (put (X.lo+3) u e)) (val (X.v 1) (put (X.lo+3) u e)) (val (X.v 2) (put (X.lo+3) u e)))
    (push (val (X.v 2) (put (X.lo+3) u e)) (fun j=>val (X.rest j) e)))≠
    betaReadM (val (X.v 0) (put (X.lo+3) u e)) (val (X.v 1) (put (X.lo+3) u e)) (S (val (X.v 2) (put (X.lo+3) u e)))
  rw [X.varPutOther 0 3 u e (by decide),X.varPutOther 1 3 u e (by decide),X.varPutOther 2 3 u e (by decide)]
  exact (stepGuardExact _ _ _ _ _ _).mp h

def movePlan (step:PR (n+2))(T:GraphPlan step X.stepArgs (X.v 4)):Plan true
    (.bAll (X.lo+2) X.N (.ex (X.lo+3) (.ex (X.lo+4)
      (.and (betaForm (X.v 0) (X.v 1) (X.v 2) (X.v 3))
        (.and (betaForm (X.v 0) (X.v 1) (.succ (X.v 2)) (X.v 4)) (compile step X.stepArgs (X.v 4))))))) :=
  bAllPlan X.N (badIndexPR step X.rest (X.v 0) (X.v 1) X.N) (moveOuter X step T)
theorem moveCorrect (step:PR (n+2))(T:GraphPlan step X.stepArgs (X.v 4)):(movePlan X step T).Correct:=⟨trivial,moveOuterCorrect _ _ _⟩
theorem moveBad (step:PR (n+2))(T:GraphPlan step X.stepArgs (X.v 4))(e:M)
    (h:∃i:M,i<ₚval X.N e∧at2 (badStepPR step X.rest (X.v 0) (X.v 1)) i e=O):Bad (movePlan X step T) e:=by
  have found:=badIndexExact _ _ _ _ _ _ h
  dsimp only at found
  unfold movePlan
  apply (bAllBad _ _ _ _).mpr
  let i:=at1 (badIndexPR step X.rest (X.v 0) (X.v 1) X.N) e
  have one:val (.var (X.lo+2)) (put (X.lo+2) i e)=i:=valPutSame _ _ _
  refine ⟨by rw [one,X.Nput];exact found.1,?_⟩
  change at1 (stepGuardPR step X.rest (X.v 0) (X.v 1) (X.lo+2)) (put (X.lo+2) i e)=O
  apply (stepGuardExact _ _ _ _ _ _).mpr
  have rr:(fun j=>val (X.rest j) (put (X.lo+2) i e))=(fun j=>val (X.rest j) e):=funext (X.restPut 2 i e)
  rw [rr,X.varPutOther 0 2 i e (by decide),X.varPutOther 1 2 i e (by decide),one]
  exact (badStepExact _ _ _ _ _ _).mp found.2

def lastInnerPlan:Plan true (.ex (X.lo+3)
    (.and (.eq (X.v 2) X.N)
      (.and (betaForm (X.v 0) (X.v 1) (X.v 2) (X.v 3)) (.eq (X.v 3) X.out)))) :=
  exPlan (lastBadPR (X.v 0) (X.v 1) X.N X.out)
    (andPlan (.eqPos (X.v 2) X.N)
      (andPlan (betaPlan (X.v 0) (X.v 1) (X.v 2) (X.v 3)) (.eqPos (X.v 3) X.out)))
theorem lastInnerCorrect:(lastInnerPlan X).Correct:=by
  unfold lastInnerPlan
  apply exCorrect
  · exact andCorrect trivial (andCorrect (betaPlanCorrect _ _ _ _ (X.not11 _) (X.not11 _) (X.not11 _) (X.not11 _)) trivial)
  · intro M _ _ e u h
    have h:=(lastBadExact _ _ _ _ _).mp h
    apply (andBad _ _ _).mpr
    let E:=put (X.lo+3) u e
    by_cases eq:val (X.v 2) e=val X.N e
    · apply Or.inr
      apply (andBad _ _ _).mpr
      by_cases eu:betaReadM (val (X.v 0) e) (val (X.v 1) e) (val (X.v 2) e)=u
      · apply Or.inr
        apply (eqPosBad _ _ _).mpr
        rw [X.varPutSame 3 u e,X.outPut]
        intro z
        apply h
        rw [←eq,eu,z]
      · apply Or.inl
        apply betaPlanBad
        rw [X.varPutOther 0 3 u e (by decide),X.varPutOther 1 3 u e (by decide),X.varPutOther 2 3 u e (by decide),X.varPutSame 3 u e]
        exact eu
    · apply Or.inl
      apply (eqPosBad _ _ _).mpr
      rw [X.varPutOther 2 3 u e (by decide),X.Nput]
      exact eq
def lastPlan:Plan true (.ex (X.lo+2) (.ex (X.lo+3)
    (.and (.eq (X.v 2) X.N)
      (.and (betaForm (X.v 0) (X.v 1) (X.v 2) (X.v 3)) (.eq (X.v 3) X.out))))) :=
  exPlan (lastBadPR (X.v 0) (X.v 1) X.N X.out) (lastInnerPlan X)
theorem lastCorrect:(lastPlan X).Correct:=by
  unfold lastPlan
  apply exCorrect _ _ (lastInnerCorrect X)
  intro M _ _ e i h
  change at1 (lastBadPR (X.v 0) (X.v 1) X.N X.out) (put (X.lo+2) i e)=O
  apply (lastBadExact _ _ _ _ _).mpr
  rw [X.varPutOther 0 2 i e (by decide),X.varPutOther 1 2 i e (by decide),X.Nput,X.outPut]
  exact (lastBadExact _ _ _ _ _).mp h
#print axioms initCorrect
#print axioms moveCorrect
#print axioms moveBad
#print axioms lastCorrect
end PALogic.Spec.PA.Signed.FalsePlan
