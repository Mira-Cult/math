import ArithmeticCalculusL2.Comprehension
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace ArithmeticCalculusL2.Named
open ArithmeticCalculusL2.Scoped L2Logic.L2
open PALogic.Spec.PA (Term)
variable {n r:Nat}

theorem vacuousNum (p:Form)(ρ:Nat→N n)(σ:Nat→Fin r)(x:Nat)
 (h:x∉p.freeNumVars):
 formula (numUp ρ x) σ p=(formula ρ σ p).num:=by
 rw [F.num,formulaRun]
 apply formulaCong _ _ (fun _ _=>rfl)
 intro y hy;unfold numUp putName
 have hn:y≠x:=fun e=>h (e ▸ hy)
 simp [hn]

/-- Every actual Hilbert axiom translates to an accepted proof in the
original static-sort LK checker satisfying its exact ACA gate. -/
theorem translateAx (p:Form)(h:L2Logic.ACA0.Axiom p)(ρ:Nat→N n)(σ:Nat→Fin r):
 Nonempty (Typed [] (formula ρ σ p)):=by
 cases h with
 | k1 a b=>exact ⟨k1 (formula ρ σ a) (formula ρ σ b)⟩
 | k2 a b c=>exact ⟨k2 (formula ρ σ a) (formula ρ σ b) (formula ρ σ c)⟩
 | k3 a b=>exact ⟨k3 (formula ρ σ a) (formula ρ σ b)⟩
 | all0Dist x a b=>exact ⟨allDistN (formula (numUp ρ x) σ a) (formula (numUp ρ x) σ b)⟩
 | all1Dist X a b=>exact ⟨allDistR (formula ρ (setUp σ X) a) (formula ρ (setUp σ X) b)⟩
 | all0Vacuous x a h=>
   simp only [formula,vacuousNum _ _ _ _ h]
   exact ⟨allVacuousN (formula ρ σ a)⟩
 | all1Vacuous X a h=>
   simp only [formula,compRealFresh _ _ _ _ h]
   exact ⟨allVacuousR (formula ρ σ a)⟩
 | all0Elim x t a h=>
   simp only [formula,formulaSubN _ _ _ _ _ h]
   rw [←subBodyN a ρ σ x (number ρ t)]
   exact ⟨allUseN (formula (numUp ρ x) σ a) (number ρ t)⟩
 | all1Elim X Y a h=>
   simp only [formula,formulaSubR _ _ _ _ _ h]
   rw [←subBodyR a ρ σ X (σ Y)]
   exact ⟨allUseR (formula ρ (setUp σ X) a) (σ Y)⟩
 | eqRefl t=>exact ⟨eqReflN (number ρ t)⟩
 | eqSubst x t u a ht hu=>
   simp only [formula,formulaSubN _ _ _ _ _ ht,formulaSubN _ _ _ _ _ hu]
   rw [←subBodyN a ρ σ x (number ρ t),←subBodyN a ρ σ x (number ρ u)]
   exact ⟨eqSubstN (formula (numUp ρ x) σ a) (number ρ t) (number ρ u)⟩
 | pa1 t=>exact ⟨pa1 (number ρ t)⟩
 | pa2 t u=>exact ⟨pa2 (number ρ t) (number ρ u)⟩
 | pa3 t=>exact ⟨pa3 (number ρ t)⟩
 | pa4 t u=>exact ⟨pa4 (number ρ t) (number ρ u)⟩
 | pa5 t=>exact ⟨pa5 (number ρ t)⟩
 | pa6 t u=>exact ⟨pa6 (number ρ t) (number ρ u)⟩
 | ltZero t=>exact ⟨lessZero (number ρ t)⟩
 | ltSucc t u=>exact ⟨lessSucc (number ρ t) (number ρ u)⟩
 | ind x a ha h0 hs=>
   rw [indTranslated _ _ _ _ h0 hs]
   exact ⟨inductionN (formula (numUp ρ x) σ a) (formulaArith _ _ _ ha)⟩
 | arithComp x X a ha hf=>
   rw [compTranslated _ _ _ _ _ hf]
   exact ⟨compNegative (formula (numUp ρ x) σ a) (formulaArith _ _ _ ha)⟩

/-- Full proof translation for the actual arithmetic-comprehension Hilbert
calculus, including any independently translated extra axioms if supplied. -/
theorem derives {T:Form→Prop}{p:Form}(h:L2Logic.ACA0.Derives T p)
 (extra:∀ a,T a→∀ n r (ρ:Nat→N n)(σ:Nat→Fin r),Nonempty (Typed [] (formula ρ σ a)))
 (ρ:Nat→N n)(σ:Nat→Fin r):Nonempty (Typed [] (formula ρ σ p)):=by
 induction h generalizing n r with
 | ax h=>exact translateAx _ h _ _
 | extra h=>exact extra _ h _ _ _ _
 | mp hp hq ih jh=>
   obtain ⟨p⟩:=ih ρ σ
   obtain ⟨q⟩:=jh ρ σ
   exact ⟨applyImp p q⟩
 | gen0 x h ih=>
   obtain ⟨p⟩:=ih (numUp ρ x) σ
   exact ⟨allIntroN p⟩
 | gen1 X h ih=>
   obtain ⟨p⟩:=ih ρ (setUp σ X)
   exact ⟨allIntroR p⟩

/-- No added assumptions: actual ACA0 Hilbert derivability supplies literal
accepted original Stock data. This is proof existence, not a uniform
executable printer of arbitrary Hilbert proof propositions. -/
theorem aca0 {p:Form}(h:L2Logic.ACA0.Derives (fun _=>False) p)
 (ρ:Nat→N n)(σ:Nat→Fin r):Nonempty (Typed [] (formula ρ σ p)):=
 derives h (fun _ h=>False.elim h) ρ σ

#print axioms translateAx
#print axioms derives
#print axioms aca0
end ArithmeticCalculusL2.Named
