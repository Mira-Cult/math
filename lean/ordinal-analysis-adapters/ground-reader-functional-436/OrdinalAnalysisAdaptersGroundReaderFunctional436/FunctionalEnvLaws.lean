import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalMatrixCongruence
/-! Capture-safe substitution for functional matrices. These are the
same syntactic guards as the original L2 proof checker. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace Ground.Elementary.Functional
open L2Logic.L2

theorem DEnvS.numIdem (e : DEnvS) (x v w : Nat) :
    (e.withNum x v).withNum x w=e.withNum x w := by
  unfold withNum
  apply congrArg (fun z : Nat→Nat => (⟨z,e.set⟩ : DEnvS))
  funext y
  by_cases h:x=y <;> simp [h]
theorem DEnvS.setIdem (e : DEnvS) (X : Nat) (v w : Nat→Nat) :
    (e.withSet X v).withSet X w=e.withSet X w := by
  unfold withSet
  apply congrArg (fun z : Nat→Nat→Nat => (⟨e.num,z⟩ : DEnvS))
  funext y
  by_cases h:X=y <;> simp [h]
theorem DEnvS.numComm (e : DEnvS) {x y : Nat} (h : x≠y) (v w : Nat) :
    (e.withNum x v).withNum y w=(e.withNum y w).withNum x v := by
  unfold withNum
  apply congrArg (fun z : Nat→Nat => (⟨z,e.set⟩ : DEnvS))
  funext z
  by_cases a:x=z <;> by_cases b:y=z <;> simp [a,b] <;> exact False.elim (h (a.trans b.symm))
theorem DEnvS.setComm (e : DEnvS) {X Y : Nat} (h : X≠Y) (v w : Nat→Nat) :
    (e.withSet X v).withSet Y w=(e.withSet Y w).withSet X v := by
  unfold withSet
  apply congrArg (fun z : Nat→Nat→Nat => (⟨e.num,z⟩ : DEnvS))
  funext z
  by_cases a:X=z <;> by_cases b:Y=z <;> simp [a,b] <;> exact False.elim (h (a.trans b.symm))

theorem termSub (e : DEnvS) (t : NumTerm) (x : Nat) (s : NumTerm) :
    (t.subst x s).eval e.num=t.eval (e.withNum x (s.eval e.num)).num := by
  induction t with
  | zero=>rfl
  | var y=>
    by_cases h:y=x
    · subst y; simp [PALogic.Spec.PA.Term.subst,PALogic.Spec.PA.Term.eval,DEnvS.withNum]
    · simp [PALogic.Spec.PA.Term.subst,PALogic.Spec.PA.Term.eval,DEnvS.withNum,h,Ne.symm h]
  | succ t ih=>simp [PALogic.Spec.PA.Term.subst,PALogic.Spec.PA.Term.eval,ih]
  | add t u ih jh=>simp [PALogic.Spec.PA.Term.subst,PALogic.Spec.PA.Term.eval,ih,jh]
  | mul t u ih jh=>simp [PALogic.Spec.PA.Term.subst,PALogic.Spec.PA.Term.eval,ih,jh]

theorem termFresh (e : DEnvS) (t : NumTerm) (x v : Nat) (h : x∉t.vars) :
    t.eval (e.withNum x v).num=t.eval e.num := by
  apply termCongr
  intro y hy
  have a : x≠y:=fun a=>h (a.symm ▸ hy)
  simp [DEnvS.withNum,a]


#print axioms termSub
end Ground.Elementary.Functional
