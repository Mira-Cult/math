import OrdinalAnalysisAdaptersPASchematic436.GeneralTemplateSpecialization
import OrdinalAnalysisAdaptersPAModel436.SourceTermShape
import OrdinalAnalysisAdaptersPAModel436.StrongQFModel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

theorem rawTermNoHighVar (t y:M)(ht:at1 termHeightPR t≠Z)(hy:t<ₚ y):
    at2 varPR t y=Z := by
  have all:∀ t:M,at1 termHeightPR t≠Z→t<ₚ y→at2 varPR t y=Z := by
    apply strongQF (fun t=>at1 termHeightPR t≠Z→t<ₚ y→at2 varPR t y=Z) (by unfold LTh LEq;pra_matrix)
    intro t ih ht hy
    rcases sourceTermShape t ht with ⟨x,rfl,hx⟩|rfl|⟨a,rfl,ha,ah⟩|⟨mul,a,b,rfl,ha,hb,ah,bh⟩
    · rw [varVar,ite_eq_right (Ne.symm (ltNe (leTrans (leSucc hx) hy)))]
    · exact varZero y
    · rw [varSucc];exact ih a ha ah (leTrans ha (leTrans (leStep _) hy))
    · rw [varBinary]
      · rw [ih a ha ah (leTrans ha (leTrans (leStep _) hy)),ih b hb bh (leTrans hb (leTrans (leStep _) hy)),condZ]
      · cases mul <;> simp
  exact all t ht hy

theorem lowCanonTerm (o t:PR k)(v:Fin k→M)
    (h:at1 termHeightPR (eval t v)≠Z)(hb:eval t v≤ₚeval o v):
    LowTerm o (canonT t) v := by
  refine ⟨?_,fun y hy=>?_⟩
  · rw [canonTE];exact (canonTValid _).mpr h
  · rw [canonTE,sndPair]
    exact rawTermNoHighVar _ _ h (leTrans (leSucc hb) hy)
theorem lowSucc (o t:PR k)(v:Fin k→M)(ht:LowTerm o t v):LowTerm o (mkSucc t) v:=by
  refine ⟨validSucc _ _ ht.1,fun y hy=>?_⟩
  rw [rawSucc,varSucc]
  exact ht.2 y hy

theorem lowAdd (o t u:PR k)(v:Fin k→M)(ht:LowTerm o t v)(hu:LowTerm o u v):
    LowTerm o (mkAdd t u) v := by
  refine ⟨validAdd _ _ _ ht.1 hu.1,fun y hy=>?_⟩
  rw [rawAdd,varBinary _ _ _ _ (Or.inl rfl),ht.2 y hy,hu.2 y hy,condZ]

theorem lowMul (o t u:PR k)(v:Fin k→M)(ht:LowTerm o t v)(hu:LowTerm o u v):
    LowTerm o (mkMul t u) v := by
  refine ⟨validMul _ _ _ ht.1 hu.1,fun y hy=>?_⟩
  rw [rawMul,varBinary _ _ _ _ (Or.inr rfl),ht.2 y hy,hu.2 y hy,condZ]

#print axioms lowCanonTerm
end PALogic.Schematic.Numeric
