import PRAL2Bridge.PRAInductionRule

/-! Literal interpretation of the original quantifier-free PRA
calculus into the original ACA0 Hilbert calculus. No semantic
validity/completeness step occurs in the transfer. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge LogicCommon.Hilbert
open Aperture.PRA.Object (Tm Fm)
variable {T : L2.Form→Prop}

theorem praLiteralTransfer {Δ : List Fm} {p : Fm}
    (d : Aperture.PRA.Object.Derives Aperture.PRA.Object.plain Δ p) :
    ∀ ρ,D T (trContext ρ Δ) (translate ρ p) := by
  induction d with
  | hyp h =>
    intro ρ
    exact hyp (List.mem_map.mpr ⟨_,h,rfl⟩)
  | weaken sub d ih =>
    intro ρ
    apply weaken (ih ρ)
    intro f hf
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hf
    exact List.mem_map.mpr ⟨q,sub q hq,rfl⟩
  | inst a σ => exact False.elim a
  | refl t => exact fun ρ=>eqReflexRule ρ t
  | symm e ih => exact fun ρ=>eqSymmRule ρ _ _ (ih ρ)
  | trans e f ih jh => exact fun ρ=>eqTransRule ρ _ _ _ (ih ρ) (jh ρ)
  | cong f ds ih => exact fun ρ=>eqCongRule ρ f _ _ (fun i=>ih i ρ)
  | nz t => exact fun ρ=>nzRule ρ t
  | inj e ih => exact fun ρ=>injRule ρ _ _ (ih ρ)
  | zero v => exact fun ρ=>zeroRule ρ v
  | proj i v => exact fun ρ=>projRule ρ v i
  | comp f g v => exact fun ρ=>compRule ρ v f g
  | recZ b r v => exact fun ρ=>recZeroRule ρ v b r
  | recS b r t v => exact fun ρ=>recSuccRule ρ t v b r
  | falseE d ih => exact fun ρ=>botElimGraph (ih ρ)
  | @impI Δ p q d ih =>
    intro ρ
    change D T (trContext ρ Δ) (.imp (translate ρ p) (translate ρ q))
    apply introImp
    apply weaken (ih ρ)
    intro f hf
    change f∈translate ρ p::trContext ρ Δ at hf
    rcases List.mem_cons.mp hf with h|h
    · subst f; simp
    · exact List.mem_append_left _ h
  | impE d e ih jh =>
    exact fun ρ=>mp (ih ρ) (jh ρ)
  | @classical Δ p d ih =>
    intro ρ
    let Γ:=trContext ρ Δ
    let P:=translate ρ p
    let H:=under T Γ
    apply H.mp (H.clavius P)
    apply introImp
    let Ψ:=Γ++[.neg P]
    let K:=under T Ψ
    have neg : D T Ψ (.imp P .bot):=K.mp (K.ex_falso P .bot) (hyp (p:=.neg P) (by simp [Ψ]))
    have raw : D T (Γ++[.imp P .bot]) .bot := by
      apply weaken (ih ρ)
      intro f hf
      change f∈(.imp P .bot)::Γ at hf
      rcases List.mem_cons.mp hf with h|h
      · subst f; simp
      · exact List.mem_append_left _ h
    exact botElimGraph (mp (weaken (introImp raw) (fun f h=>List.mem_append_left _ h)) neg)
  | @induction Δ p t k fresh base step ih jh =>
    exact fun ρ=>inductionRule Δ p t k fresh ρ ih jh

/-- Empty-context consequence in the exact existing L2 derivability
predicate, with the identity free-variable interpretation. -/
theorem praLiteralTheorem {p : Fm}
    (d : Aperture.PRA.Object.Derives Aperture.PRA.Object.plain [] p) :
    L2Logic.ACA0.Derives T (translate Term.var p) :=
  praLiteralTransfer d Term.var

#print axioms praLiteralTransfer
#print axioms praLiteralTheorem
end L2Logic.ACA0.Context
