import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalPositiveReceipt
import L2Logic.ArithmeticRelations
/-! Local receipt checks separate from global truth. An existential
choice can be correct on the particular environment selected by an
outer binder even if the same recipe would not choose a witness
at every unrelated environment. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 Aperture.Bridge Aperture.Code Aperture.Batch

def PositiveReceipt.passes {Γ p} (a : PositiveReceipt Γ p) (f : Nat→Nat) (ρ : DEnv Γ) : Prop :=
  a.bridge.test.den f ρ (a.code.den f ρ)=0

theorem PositiveReceipt.and_pass {Γ p q} (a : PositiveReceipt Γ p) (b : PositiveReceipt Γ q)
    (f : Nat→Nat) (ρ : DEnv Γ) (ha:a.passes f ρ) (hb:b.passes f ρ) :
    (a.and b).passes f ρ := by
  change (a.bridge.and b.bridge).test.den f ρ ((bin (pair (.proj 0) (.proj 1)) a.code b.code).den f ρ)=0
  apply (andSigmaTestExact a.bridge b.bridge f ρ _).mpr
  rw [bin_den]
  have ep : test (pair (.proj 0) (.proj 1)) (a.code.den f ρ) (b.code.den f ρ)=encode (a.code.den f ρ) (b.code.den f ρ):=by
    unfold test
    rw [runPair]
    rfl
  rw [ep,decoded]
  exact ⟨ha,hb⟩

theorem PositiveReceipt.ex_pass {Γ p} (x : Nat) (n : Term Γ .nat) (a : PositiveReceipt (.nat::Γ) p)
    (f : Nat→Nat) (ρ : DEnv Γ) (h : a.passes f (extendD ρ (n.den f ρ))) :
    (PositiveReceipt.ex x n a).passes f ρ := by
  change (exTest a.bridge).den f ρ ((bin (pair (.proj 0) (.proj 1)) n (a.code.subst (Sub.single n))).den f ρ)=0
  rw [exTestExact,bin_den]
  change a.bridge.test.den f (extendD ρ (decode ((pair (.proj 0) (.proj 1):PR 2).eval
    (cons (n.den f ρ) (cons ((a.code.subst (Sub.single n)).den f ρ) Fin.elim0)))).1)
    (decode ((pair (.proj 0) (.proj 1):PR 2).eval (cons (n.den f ρ) (cons ((a.code.subst (Sub.single n)).den f ρ) Fin.elim0)))).2=0
  rw [runPair,decoded,Term.subst_den (Sub.single n) a.code f (extendD ρ (n.den f ρ)) ρ (fun {_} i=>Sub.single_den n f ρ i)]
  exact h

theorem PositiveReceipt.bAll_pass {Γ p} (e : Env Γ) (x : Nat) (t : NumTerm)
    (a : PositiveReceipt (.nat::Γ) p) (f : Nat→Nat) (ρ : DEnv Γ)
    (h : ∀ i<(term e t).den f ρ,a.passes f (extendD (A:=.nat) ρ i)) :
    (PositiveReceipt.bAll e x t a).passes f ρ := by
  change (a.bridge.bAll (term e t) x t).test.den f ρ ((tableCode (term e t) (.lam a.code)).den f ρ)=0
  apply (bAllTestExact a.bridge (term e t) x t f ρ _).mpr
  intro i hi
  rw [tableCodeExact,tableLookupExact _ _ _ hi]
  exact h i hi

theorem truth_ofPA (p : PALogic.Spec.PA.Form) (e : DEnvS) :
    truth e (L2.ofPA p)↔p.holds e.num := by
  induction p generalizing e with
  | eq t u=>rfl
  | lt t u=>rfl
  | imp p q hp hq=>exact imp_congr (hp e) (hq e)
  | neg p hp=>exact not_congr (hp e)
  | all x p ih=>
    change (∀ n,truth (e.withNum x n) (L2.ofPA p))↔∀ n,p.holds (PALogic.Spec.PA.Env.update e.num x n)
    apply forall_congr'
    intro n
    have eq :(e.withNum x n).num=PALogic.Spec.PA.Env.update e.num x n:=by
      funext j
      by_cases h:x=j
      · subst j; simp [DEnvS.withNum,PALogic.Spec.PA.Env.update]
      · simp [DEnvS.withNum,PALogic.Spec.PA.Env.update,h,Ne.symm h]
    rw [←eq]
    exact ih (e.withNum x n)

#print axioms PositiveReceipt.ex_pass
#print axioms PositiveReceipt.bAll_pass
#print axioms truth_ofPA
end Ground.Elementary.Functional
