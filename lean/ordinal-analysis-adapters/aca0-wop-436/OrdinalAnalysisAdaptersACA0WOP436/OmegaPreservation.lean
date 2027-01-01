import OrdinalAnalysisAdaptersACA0WOP436.OmegaPreservationScope

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

theorem preservationContext :
    D T [linearF,wellOrderFormula inDom inLess] (wellOrderFormula powDom powLess) := by
  let Γ:List L2.Form:=[linearF,wellOrderFormula inDom inLess]
  let Δ:=Γ++[rawBad 4]
  let Ψ:=Δ++[rangeSpec 4 5 6]
  let goal:=L2.Form.eq (.succ .zero) .zero
  have lin:D T Ψ linearF:=hyp (by simp [Ψ,Δ,Γ])
  have wo:D T Ψ (wellOrderFormula inDom inLess):=hyp (by simp [Ψ,Δ,Γ])
  have bad:D T Ψ (rawBad 4):=hyp (by simp [Ψ,Δ])
  have spec:D T Ψ (rangeSpec 4 5 6):=hyp (by simp [Ψ])
  have br:=rangeBad 4 5 6 bad spec
  have cn:∀ k<3,∀ f∈Ψ,k∉f.freeNumVars:=by
    intro k _ f hf
    simp [Ψ,Δ,Γ] at hf
    rcases hf with e|e|e|e <;> subst f
    · unfold linearF;rw [closedNumerical];simp
    · exact sourceWONum k
    · exact rawBadNum 4 k
    · exact relationFiberFreshNumber (rangePredicate 4) Fin.elim0 5 6 k (fun j=>Fin.elim0 j)
  have cs:∀ f∈Ψ,0∉f.freeSetVars:=by
    intro f hf
    simp [Ψ,Δ,Γ] at hf
    rcases hf with e|e|e|e <;> subst f
    · exact linearSets 0 (by decide) (by decide)
    · exact sourceWOSets 0 (by decide) (by decide)
    · exact rawBadSets 4 0 (by decide) (by decide) (by decide)
    · exact rangeSpecSet 4 5 6 0 (by decide) (by decide)
  have contra:D T Ψ goal:=badRangeImpossible 5 goal (by decide) lin wo br cn cs
  have ex:D T Δ (.ex1 5 (rangeSpec 4 5 6)):=relationFiberDerives (rangePredicate 4) Fin.elim0 5 6 (by rw [compileSetNames];decide)
  have no:D T Δ goal:=ex1Elim ex contra (by
    intro f hf;simp [Δ,Γ] at hf
    rcases hf with e|e|e <;> subst f
    · exact linearSets 5 (by decide) (by decide)
    · exact sourceWOSets 5 (by decide) (by decide)
    · exact rawBadSets 4 5 (by decide) (by decide) (by decide)) (by simp [goal,L2.Form.freeSetVars])
  have no4:D T Γ (.neg (rawBad 4)):=mp ((under T Γ).contrapos (introImp no)) (lift (.ax (.pa1 .zero)))
  have all4:D T Γ (.all1 4 (.neg (rawBad 4))):=gen1 no4 (by
    intro f hf;simp [Γ] at hf
    rcases hf with e|e <;> subst f
    · exact linearSets 4 (by decide) (by decide)
    · exact sourceWOSets 4 (by decide) (by decide))
  have no0:=all1Elim all4 0 (arithSafeSet _ 4 0 (rawBadArith 4))
  have no0':D T Γ (.neg (badGraph powDom powLess)):=by simpa only [L2.Form.subst1,rawBadSubst] using no0
  exact gen1 no0' (by
    intro f hf;simp at hf
    rcases hf with e|e <;> subst f
    · exact linearSets 0 (by decide) (by decide)
    · exact sourceWOSets 0 (by decide) (by decide))

theorem preservationDerives (T:L2.Form→Prop):L2Logic.ACA0.Derives T preservationFormula:=by
  apply (show D T [] preservationFormula → L2Logic.ACA0.Derives T preservationFormula from fun h=>h)
  unfold preservationFormula
  apply gen1 _ (by simp)
  apply gen1 _ (by simp)
  apply introImp
  apply introImp
  exact preservationContext

#print axioms preservationContext
#print axioms preservationDerives
end L2Logic.OmegaExponent
