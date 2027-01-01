import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressLogic
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID
namespace UniformInitial
variable {V : Type} {B : Bank} {truth : V → Nat → List Nat → Bool}
def eigenSub (i : Nat) (n : Nat) : NTerm := if n=i then .var 0 else .var (n+1)

theorem eigenSubContext (i : Nat) (A : Formula) (h : i∉A.free) :
    A.subst (eigenSub i)=A.rename Nat.succ := by
  rw [Formula.rename_as_subst]
  apply A.subst_congr
  intro n hn
  simp [eigenSub,show n≠i from fun he=>h (he ▸ hn)]

theorem eigenSubBody (i : Nat) (A : Formula) (h : i∉(Formula.all A).free) :
    (A.at (.var i)).subst (eigenSub i)=A := by
  rw [Formula.at,Formula.subst_comp]
  conv_rhs => rw [←Formula.subst_var A]
  apply Formula.subst_congr
  intro n hn
  cases n with
  | zero => simp [argSub,NTerm.subst,eigenSub]
  | succ n =>
    have hn' : n≠i := by
      intro he
      have hm : n∈(Formula.all A).free := mem_bindFree.mpr hn
      exact h (he ▸ hm)
    simp [argSub,NTerm.subst,eigenSub,hn']

/-- Fresh numerical constants in a finite proof are ordinary
eigenvariables after literal substitution. -/
def freshGeneralize (v : V) (hB : B.scoped) (Γ : Sequent) (A : Formula) (i : Nat)
    (hA : i∉(Formula.all A).free) (hΓ : ∀ p∈Γ,i∉p.free)
    (d : UniformInitial B truth (A.at (.var i)::Γ)) :
    UniformInitial B truth (.all A::Γ) := by
  apply all A
  have q := d.subst v hB (eigenSub i)
  have e : (A.at (.var i)::Γ).map (Formula.subst (eigenSub i)) =
      A::Γ.map (Formula.rename Nat.succ) := by
    simp only [List.map_cons,eigenSubBody i A hA,List.cons.injEq,true_and]
    exact List.map_congr_left (fun p hp=>eigenSubContext i p (hΓ p hp))
  rw [e] at q
  exact q

#print axioms freshGeneralize
end UniformInitial
end ParameterFreeReaders.Buchholz.ID
