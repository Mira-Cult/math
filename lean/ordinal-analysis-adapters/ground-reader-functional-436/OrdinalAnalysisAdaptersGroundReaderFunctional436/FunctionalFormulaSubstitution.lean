import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalEnvLaws
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace Ground.Elementary.Functional
open L2Logic.L2

theorem holdsAll0 (e : DEnvS) (x : Nat) (p : Form) :
    holds e (.all0 x p)=forallMatrix .nat (fun z=>holds (e.withNum x z) p) := by
  funext w c
  cases c
  rfl

theorem holdsAll1 (e : DEnvS) (X : Nat) (p : Form) :
    holds e (.all1 X p)=forallMatrix FTy (fun z=>holds (e.withSet X z) p) := by
  funext w c
  cases c
  rfl

theorem replaceFormulaRight {p q r : Form} (a b : DEnvS) (h : q=r) (s : shape p=shape q)
    (v : Matrix.Equivalent (s.trans (congrArg shape h)) (holds a p) (holds b r)) :
    Matrix.Equivalent s (holds a p) (holds b q) := by
  subst r
  exact v

theorem functionalSub0 (p : Form) (x : Nat) (s : NumTerm) (safe : SafeSubst0 x s p) (e : DEnvS) :
    Matrix.Equivalent (shapeSub0 p x s).symm (holds (e.withNum x (s.eval e.num)) p) (holds e (p.subst0 x s)) := by
  induction p generalizing e with
  | eq t u=>
    intro w c
    cases w
    cases c
    simp [holds,Form.subst0,termSub]
  | lt t u=>
    intro w c
    cases w
    cases c
    simp [holds,Form.subst0,termSub]
  | mem t X=>
    intro w c
    cases w
    cases c
    simp [holds,Form.subst0,termSub,DEnvS.withNum]
  | imp p q ih jh=>
    exact Matrix.Equivalent.imp (shapeSub0 p x s).symm (shapeSub0 q x s).symm (ih safe.1 e) (jh safe.2 e)
  | neg p ih=>
    exact Matrix.Equivalent.neg (shapeSub0 p x s).symm (ih safe e)
  | all0 y p ih=>
    by_cases k:y=x
    · subst y
      have ef : (Form.all0 x p).subst0 x s=Form.all0 x p:=by simp [Form.subst0]
      apply replaceFormulaRight _ _ ef
      simp only [holdsAll0]
      exact Matrix.Equivalent.all .nat (P:=fun z=>holds ((e.withNum x (s.eval e.num)).withNum x z) p)
        (Q:=fun z=>holds (e.withNum x z) p) rfl (by
          intro z
          rw [DEnvS.numIdem]
          exact Matrix.Equivalent.refl (fun _ _=>Iff.rfl))
    · have h:=safe.resolve_left k
      have ef : (Form.all0 y p).subst0 x s=Form.all0 y (p.subst0 x s):=by simp [Form.subst0,k]
      apply replaceFormulaRight _ _ ef
      simp only [holdsAll0]
      exact Matrix.Equivalent.all .nat (P:=fun z=>holds ((e.withNum x (s.eval e.num)).withNum y z) p)
        (Q:=fun z=>holds (e.withNum y z) (p.subst0 x s)) (shapeSub0 p x s).symm (by
          intro z
          have v:=ih h.2 (e.withNum y z)
          rw [termFresh e s y z h.1,DEnvS.numComm e k] at v
          exact v)
  | all1 X p ih=>
    have ef : (Form.all1 X p).subst0 x s=Form.all1 X (p.subst0 x s):=rfl
    apply replaceFormulaRight _ _ ef
    simp only [holdsAll1]
    exact Matrix.Equivalent.all FTy (P:=fun z=>holds ((e.withNum x (s.eval e.num)).withSet X z) p)
      (Q:=fun z=>holds (e.withSet X z) (p.subst0 x s)) (shapeSub0 p x s).symm
      (fun a=>ih safe (e.withSet X a))

theorem functionalSub1 (p : Form) (X Y : Nat) (safe : SafeSubst1 X Y p) (e : DEnvS) :
    Matrix.Equivalent (shapeSub1 p X Y).symm (holds (e.withSet X (e.set Y)) p) (holds e (p.subst1 X Y)) := by
  induction p generalizing e with
  | eq t u=>
    intro w c
    cases w
    cases c
    rfl
  | lt t u=>
    intro w c
    cases w
    cases c
    rfl
  | mem t Z=>
    intro w c
    cases w
    cases c
    by_cases k:Z=X
    · subst Z; simp [holds,Form.subst1,DEnvS.withSet]
    · simp [holds,Form.subst1,DEnvS.withSet,k,Ne.symm k]
  | imp p q ih jh=>
    exact Matrix.Equivalent.imp (shapeSub1 p X Y).symm (shapeSub1 q X Y).symm (ih safe.1 e) (jh safe.2 e)
  | neg p ih=>
    exact Matrix.Equivalent.neg (shapeSub1 p X Y).symm (ih safe e)
  | all0 x p ih=>
    have ef : (Form.all0 x p).subst1 X Y=Form.all0 x (p.subst1 X Y):=rfl
    apply replaceFormulaRight _ _ ef
    simp only [holdsAll0]
    exact Matrix.Equivalent.all .nat (P:=fun z=>holds ((e.withSet X (e.set Y)).withNum x z) p)
      (Q:=fun z=>holds (e.withNum x z) (p.subst1 X Y)) (shapeSub1 p X Y).symm
      (fun n=>ih safe (e.withNum x n))
  | all1 Z p ih=>
    by_cases k:Z=X
    · subst Z
      have ef : (Form.all1 X p).subst1 X Y=Form.all1 X p:=by simp [Form.subst1]
      apply replaceFormulaRight _ _ ef
      simp only [holdsAll1]
      exact Matrix.Equivalent.all FTy (P:=fun z=>holds ((e.withSet X (e.set Y)).withSet X z) p)
        (Q:=fun z=>holds (e.withSet X z) p) rfl (by
          intro a
          rw [DEnvS.setIdem]
          exact Matrix.Equivalent.refl (fun _ _=>Iff.rfl))
    · have h:=safe.resolve_left k
      have ef : (Form.all1 Z p).subst1 X Y=Form.all1 Z (p.subst1 X Y):=by simp [Form.subst1,k]
      apply replaceFormulaRight _ _ ef
      simp only [holdsAll1]
      exact Matrix.Equivalent.all FTy (P:=fun z=>holds ((e.withSet X (e.set Y)).withSet Z z) p)
        (Q:=fun z=>holds (e.withSet Z z) (p.subst1 X Y)) (shapeSub1 p X Y).symm (by
          intro a
          have v:=ih h.2 (e.withSet Z a)
          have ey : (e.withSet Z a).set Y=e.set Y:=by simp [DEnvS.withSet,h.1]
          rw [ey,DEnvS.setComm e k] at v
          exact v)

#print axioms functionalSub0
#print axioms functionalSub1
end Ground.Elementary.Functional
