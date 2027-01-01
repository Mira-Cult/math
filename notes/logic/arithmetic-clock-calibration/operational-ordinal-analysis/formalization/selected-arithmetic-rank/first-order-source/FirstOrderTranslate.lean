import FirstLessGate
import FirstOrderRename
import ArithmeticHenkin.FirstOrderHilbert

/-! The actual predicate-expanded first-order Hilbert proof translates
to original Stock derivation data, with its unbounded first-order gate.
Opaque set-quantified subformulas are erased before translating the
logical schemata. No set rule or comprehension is inserted. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
namespace ArithmeticCalculusL2.Named
open Scoped L2Logic.L2
open L2Logic.ACA0.FirstOrder
open PALogic.Spec.PA (Term)
variable {n r:Nat}
abbrev FirstCertificate {n r:Nat}(a:F n r):Type:=
  {p:Typed [] a // FirstTyped p}

theorem firstErasedAx (p:Form)(h:L2Logic.ACA0.FirstOrder.Axiom p)(ρ:Nat→N n)(σ:Nat→Fin r):
    Nonempty (FirstCertificate (formula ρ σ (erase p))):=by
  have flat (a:Form)(ρ:Nat→N n)(σ:Nat→Fin r):(formula ρ σ (erase a)).flat:=formulaArith _ _ _ (eraseArith _)
  cases h with
  | k1 a b=>exact ⟨⟨k1 _ _,firstK1 _ _⟩⟩
  | k2 a b c=>exact ⟨⟨k2 _ _ _,firstK2 (flat a ρ σ) (flat b ρ σ) (flat c ρ σ)⟩⟩
  | k3 a b=>exact ⟨⟨k3 _ _,firstK3 (flat a ρ σ) (flat b ρ σ)⟩⟩
  | all0Dist x a b=>
    exact ⟨⟨allDistN _ _,firstAllDistN (formulaArith _ _ _ (eraseArith a)) (formulaArith _ _ _ (eraseArith b))⟩⟩
  | all0Vacuous x a h=>
    have e:x∉(erase a).freeNumVars:=fun h' => h (eraseVars a x h')
    simp only [erase,formula,vacuousNum (erase a) ρ σ x e]
    exact ⟨⟨allVacuousN _,firstAllVacuousN _⟩⟩
  | all0Elim x t a h=>
    have h':SafeSubst0 x t (erase a):=eraseSafe a x t h
    simp only [erase,eraseSubst,formula,formulaSubN _ _ _ _ _ h']
    rw [←subBodyN (erase a) ρ σ x (number ρ t)]
    exact ⟨⟨allUseN _ _,firstAllUseN (formulaArith _ _ _ (eraseArith a)) _⟩⟩
  | rename0 x y a xy fresh safe=>
    have hf:y∉(erase a).freeNumVars:=fun hy=>fresh (eraseVars a y hy)
    have hs:=eraseSafe a x (.var y) safe
    simp only [erase,eraseSubst]
    rw [show formula ρ σ (.imp (.all0 y ((erase a).subst0 x (.var y))) (.all0 x (erase a))) =
      .imp (formula ρ σ (.all0 x (erase a))) (formula ρ σ (.all0 x (erase a))) from
      congrArg (fun q=>F.imp q (formula ρ σ (.all0 x (erase a)))) (rename0Parity (erase a) ρ σ x y xy hf hs)]
    exact ⟨⟨introImp (assumption (.head _)),by simp⟩⟩
  | eqRefl t=>exact ⟨⟨eqReflN _,firstEqReflN _⟩⟩
  | eqSubst x t u a ht hu=>
    have ht':=eraseSafe a x t ht
    have hu':=eraseSafe a x u hu
    simp only [erase,eraseSubst,formula,formulaSubN _ _ _ _ _ ht',formulaSubN _ _ _ _ _ hu']
    rw [←subBodyN (erase a) ρ σ x (number ρ t),←subBodyN (erase a) ρ σ x (number ρ u)]
    exact ⟨⟨eqSubstN _ _ _,firstEqSubstN (formulaArith _ _ _ (eraseArith a)) _ _⟩⟩
  | pa1 t=>exact ⟨⟨pa1 _,firstPa1 _⟩⟩
  | pa2 t u=>exact ⟨⟨pa2 _ _,firstPa2 _ _⟩⟩
  | pa3 t=>exact ⟨⟨pa3 _,firstPa3 _⟩⟩
  | pa4 t u=>exact ⟨⟨pa4 _ _,firstPa4 _ _⟩⟩
  | pa5 t=>exact ⟨⟨pa5 _,firstPa5 _⟩⟩
  | pa6 t u=>exact ⟨⟨pa6 _ _,firstPa6 _ _⟩⟩
  | ltZero t=>exact ⟨⟨lessZero _,firstLessZero _⟩⟩
  | ltSucc t u=>exact ⟨⟨lessSucc _ _,firstLessSucc _ _⟩⟩
  | ind x a ha h0 hs=>
    have e:erase (inductionAx x a)=inductionAx x a:=by
      simp [inductionAx,erase,eraseSubst,eraseId a ha]
    rw [e,indTranslated _ _ _ _ h0 hs]
    exact ⟨⟨inductionN _ (formulaArith _ _ _ ha),firstInductionN _ _⟩⟩

theorem firstErasedDerives {T:Form→Prop}{p:Form}(h:L2Logic.ACA0.FirstOrder.Derives T p)
    (extra:∀ a,T a→∀ n r (ρ:Nat→N n)(σ:Nat→Fin r),
      Nonempty (FirstCertificate (formula ρ σ (erase a))))
    (ρ:Nat→N n)(σ:Nat→Fin r):Nonempty (FirstCertificate (formula ρ σ (erase p))):=by
  induction h generalizing n r with
  | ax h=>exact firstErasedAx _ h _ _
  | extra h=>exact extra _ h _ _ _ _
  | @mp p q h₁ h₂ ih jh=>
    obtain ⟨a⟩:=ih ρ σ
    obtain ⟨b⟩:=jh ρ σ
    have hp:(formula ρ σ (erase p)).flat:=formulaArith _ _ _ (eraseArith _)
    have hq:(formula ρ σ (erase q)).flat:=formulaArith _ _ _ (eraseArith _)
    exact ⟨⟨applyImp a.val b.val,(firstApplyImp _ _).mpr ⟨⟨hp,hq⟩,a.property,b.property⟩⟩⟩
  | gen0 x h ih=>
    obtain ⟨a⟩:=ih (numUp ρ x) σ
    exact ⟨⟨allIntroN a.val,(firstAllIntroN _).mpr a.property⟩⟩

theorem firstDerives {p:Form}(h:L2Logic.ACA0.FirstOrder.Derives (fun _=>False) p)(ha:IsArith p)
    (ρ:Nat→N n)(σ:Nat→Fin r):Nonempty (FirstCertificate (formula ρ σ p)):=by
  have e:=firstErasedDerives h (fun _ h=>False.elim h) ρ σ
  rwa [eraseId p ha] at e

#print axioms firstErasedAx
#print axioms firstDerives
end ArithmeticCalculusL2.Named
