import L2Logic.RelationFreshQuantifier

/-! Context-uniform derivability equivalences are congruences for the
actual Hilbert connectives. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem impDerivabilityCongr (p q r s : L2.Form)
    (hp : ∀ Δ,D T Δ p↔D T Δ r) (hq : ∀ Δ,D T Δ q↔D T Δ s) :
    D T Γ (.imp p q)↔D T Γ (.imp r s) := by
  constructor
  · intro h
    apply introImp
    let Δ:=Γ++[r]
    have hr:D T Δ r:=hyp (by simp [Δ])
    exact (hq Δ).mp (mp (weaken h (fun f hf=>List.mem_append_left _ hf)) ((hp Δ).mpr hr))
  · intro h
    apply introImp
    let Δ:=Γ++[p]
    have hr:D T Δ p:=hyp (by simp [Δ])
    exact (hq Δ).mpr (mp (weaken h (fun f hf=>List.mem_append_left _ hf)) ((hp Δ).mp hr))

theorem iffDerivabilityCongr (p q r s : L2.Form)
    (hp : ∀ Δ,D T Δ p↔D T Δ r) (hq : ∀ Δ,D T Δ q↔D T Δ s) :
    D T Γ (.iff p q)↔D T Γ (.iff r s) := by
  let H:=under T Γ
  constructor
  · intro h
    exact H.and_intro ((impDerivabilityCongr p q r s hp hq).mp (H.iff_mp h))
      ((impDerivabilityCongr q p s r hq hp).mp (H.iff_mpr h))
  · intro h
    exact H.and_intro ((impDerivabilityCongr p q r s hp hq).mpr (H.iff_mp h))
      ((impDerivabilityCongr q p s r hq hp).mpr (H.iff_mpr h))

#print axioms iffDerivabilityCongr
end L2Logic.ACA0.Context

namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.Spec.PA L2Logic.ACA0.Context
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem allFourIntro {m : Nat} (r : Relation (m+1+1+1+1)) (ts : Fin m→Term)
    (h:∀ a b c d : Term,D T Γ (r.compile (Fin.cases d (Fin.cases c (Fin.cases b (Fin.cases a ts)))))) :
    D T Γ ((Relation.all (.all (.all (.all r)))).compile ts) := by
  apply allCompileIntroFresh (.all (.all (.all r))) ts []
  intro a _ _ _
  apply allCompileIntroFresh (.all (.all r)) (Fin.cases (.var a) ts) []
  intro b _ _ _
  apply allCompileIntroFresh (.all r) (Fin.cases (.var b) (Fin.cases (.var a) ts)) []
  intro c _ _ _
  apply allCompileIntroFresh r (Fin.cases (.var c) (Fin.cases (.var b) (Fin.cases (.var a) ts))) []
  intro d _ _ _
  exact h _ _ _ _

theorem allFourElim {m : Nat} (r : Relation (m+1+1+1+1)) (ts : Fin m→Term) (a b c d : Term)
    (h:D T Γ ((Relation.all (.all (.all (.all r)))).compile ts)) :
    D T Γ (r.compile (Fin.cases d (Fin.cases c (Fin.cases b (Fin.cases a ts))))) :=
  allCompileElim r _ d (allCompileElim (.all r) _ c (allCompileElim (.all (.all r)) _ b (allCompileElim (.all (.all (.all r))) ts a h)))

#print axioms allFourIntro
#print axioms allFourElim
end L2Logic.Arithmetized.Relation
