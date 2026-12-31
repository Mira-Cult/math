import PRAL2Bridge.PRAFormulaGraph
import L2Logic.PRGraphSuccessor

/-! Relational graph semantics of the literal equality and PR rules. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open Aperture.PRA.Object (Tm Fm)
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem withTermValues {k : Nat} (v : Fin k→Tm) (ρ : Nat→Term) (goal : L2.Form)
    (branch : ∀ Δ (zs : Fin k→Term), (∀ f∈Γ,f∈Δ)→
      (∀ i,D T Δ (termGraph (v i) ρ (zs i)))→D T Δ goal) : D T Γ goal := by
  let t:=Tm.op .zero v
  apply withTermValue t ρ goal []
  intro y _ d
  apply withTermOp .zero v ρ (.var y) d goal []
  intro Δ zs ext ds _
  exact branch Δ zs (fun f h=>ext f (List.mem_append_left _ h)) ds

theorem termZeroGraph (ρ : Nat→Term) : D T Γ (termGraph Tm.zero ρ .zero) := by
  apply termOpIntro (.zero : PR 0) Fin.elim0 ρ Fin.elim0 .zero (fun i=>Fin.elim0 i)
  exact eqRefl .zero

theorem termSuccGraph (ρ : Nat→Term) (t : Tm) (a : Term)
    (d : D T Γ (termGraph t ρ a)) : D T Γ (termGraph t.succ ρ (.succ a)) := by
  apply termOpIntro .succ (Aperture.PRA.push t Fin.elim0) ρ (Fin.cases a Fin.elim0) (.succ a)
  · intro i
    refine Fin.cases d (fun j=>Fin.elim0 j) i
  · exact eqRefl _

theorem eqReflexRule (ρ : Nat→Term) (t : Tm) : D T Γ (translate ρ (.eq t t)) := by
  apply withTermValue t ρ _ []
  intro y _ d
  exact eqIntro t t ρ (.var y) (.var y) d d (eqRefl _)

theorem eqSymmRule (ρ : Nat→Term) (t u : Tm) (d : D T Γ (translate ρ (.eq t u))) :
    D T Γ (translate ρ (.eq u t)) := by
  apply withEqValue t u ρ d _
  intro Δ y _ a b
  exact eqIntro u t ρ (.var y) (.var y) b a (eqRefl _)

theorem eqTransRule (ρ : Nat→Term) (t u v : Tm) (d : D T Γ (translate ρ (.eq t u)))
    (e : D T Γ (translate ρ (.eq u v))) : D T Γ (translate ρ (.eq t v)) := by
  apply withEqValue t u ρ d _
  intro Δ y ext a b
  apply withEqValue u v ρ (weaken e ext) _
  intro Φ z ext' c f
  have yz := termFunctional u ρ (.var y) (.var z) Φ (weaken b ext') c
  exact eqIntro t v ρ (.var y) (.var z) (weaken a ext') f yz

theorem eqCongRule {k : Nat} (ρ : Nat→Term) (f : PR k) (v w : Fin k→Tm)
    (d : ∀ i,D T Γ (translate ρ (.eq (v i) (w i)))) :
    D T Γ (translate ρ (.eq (.op f v) (.op f w))) := by
  apply withTermValues v ρ _
  intro Δ zs ext ds
  apply withTermValues w ρ _
  intro Φ ws ext' es
  apply withGraphValue f zs _ []
  intro y _ h
  let Ψ:=Φ++[graph f zs (.var y)]
  have ext2 : ∀ q∈Φ,q∈Ψ:=fun q h=>List.mem_append_left _ h
  have e (i : Fin k) : D T Ψ (.eq (zs i) (ws i)) :=
    eqElim (v i) (w i) ρ (zs i) (ws i)
      (weaken (d i) (fun q h=>ext2 q (ext' q (ext q h))))
      (weaken (ds i) (fun q h=>ext2 q (ext' q h))) (weaken (es i) ext2)
  have dv := termOpIntro f v ρ zs (.var y) (fun i=>weaken (ds i) (fun q h=>ext2 q (ext' q h))) h
  have dw := termOpIntro f w ρ ws (.var y) (fun i=>weaken (es i) ext2) (graphEqArgs f zs ws (.var y) e h)
  exact eqIntro (.op f v) (.op f w) ρ (.var y) (.var y) dv dw (eqRefl _)

#print axioms eqCongRule
end L2Logic.ACA0.Context
