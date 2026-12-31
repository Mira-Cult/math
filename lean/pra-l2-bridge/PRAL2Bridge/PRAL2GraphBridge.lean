import PRAL2Bridge.PRALiteralTransfer

/-! Read back translated equalities of a primitive-recursive function's
variable arguments as the original PA graph formula. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open Aperture.PRA.Object (Tm Fm)
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem translateOpEqValues {k : Nat} (f : PR k) (v : Fin k→Tm) (u : Tm) (ρ : Nat→Term)
    (ts : Fin k→Term) (out : Term)
    (args : ∀ i,D T Γ (termGraph (v i) ρ (ts i))) (val : D T Γ (termGraph u ρ out)) :
    D T Γ (translate ρ (.eq (.op f v) u)) ↔ D T Γ (graph f ts out) := by
  constructor
  · intro d
    apply withEqValue (.op f v) u ρ d _
    intro Δ y ext vals result
    apply withTermOp f v ρ (.var y) vals _ []
    intro Φ zs ext' ds res
    have ext0 : ∀ q∈Γ,q∈Φ:=fun q h=>ext' q (ext q h)
    have eqs (i : Fin k) := termFunctional (v i) ρ (zs i) (ts i) Φ (ds i) (weaken (args i) ext0)
    have eqOut := termFunctional u ρ (.var y) out Φ (weaken result ext') (weaken val ext0)
    exact graphEqOutput f ts eqOut (graphEqArgs f zs ts (.var y) eqs res)
  · intro d
    exact eqIntro (.op f v) u ρ out out (termOpIntro f v ρ ts out args d) val (eqRefl _)

theorem translateOpEq {k : Nat} (f : PR k) (v : Fin k→Nat) (o : Nat) (ρ : Nat→Term) :
    D T Γ (translate ρ (.eq (.op f (fun i=>.var (v i))) (.var o))) ↔
      D T Γ (graph f (fun i=>ρ (v i)) (ρ o)) :=
  translateOpEqValues f (fun i=>.var (v i)) (.var o) ρ (fun i=>ρ (v i)) (ρ o)
    (fun i=>(termVar (v i) ρ (ρ (v i)) Γ).mpr (eqRefl _))
    ((termVar o ρ (ρ o) Γ).mpr (eqRefl _))

/-- A literal PRA theorem of an equation with arbitrary PR symbol
becomes the actual existing PA beta-graph derivation. -/
theorem praGraphTheorem {k : Nat} (f : PR k) (v : Fin k→Nat) (o : Nat) (ρ : Nat→Term)
    (d : Aperture.PRA.Object.Derives Aperture.PRA.Object.plain []
      (.eq (.op f (fun i=>.var (v i))) (.var o))) :
    L2Logic.ACA0.Derives T (graph f (fun i=>ρ (v i)) (ρ o)) :=
  (translateOpEq f v o ρ).mp (praLiteralTransfer d ρ)

#print axioms translateOpEq
#print axioms praGraphTheorem
end L2Logic.ACA0.Context
