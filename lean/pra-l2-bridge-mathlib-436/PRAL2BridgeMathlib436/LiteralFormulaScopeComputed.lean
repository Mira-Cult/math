import PRAL2BridgeMathlib436.LiteralFormulaScopeSound

/-! Lift the full literal scope-invariance theorem to arbitrary computed
formula and assignment arguments; also reindex satisfaction under an
irrelevant fresh numerical parameter. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local notation "pair" => Aperture.Code.pair

theorem computedScopeIff {m : Nat} {R S : Nat} (h:InstanceRules T Γ R S)
    (p a b c d : PR m) (ts : Fin m→Term) (ok:D T Γ (graph (scopeGuard p a b c d) ts (.num 1))) :
    D T Γ ((satCode S p a b).compile ts) ↔ D T Γ ((satCode S p c d).compile ts) := by
  let gs:=scopePrograms p a b c d
  have branch {Δ : List L2.Form} (ext:∀ f∈Γ,f∈Δ) (zs:Fin 5→Term)
      (ds:∀ i,D T Δ (graph (gs i) ts (zs i))) :
      D T Δ ((satCode S p a b).compile ts) ↔ D T Δ ((satCode S p c d).compile ts) := by
    let pv:=zs 4;let av:=zs 3;let bv:=zs 2;let cv:=zs 1;let dv:=zs 0
    have dp:D T Δ (graph p ts pv):=ds 4
    have da:D T Δ (graph a ts av):=ds 3
    have db:D T Δ (graph b ts bv):=ds 2
    have dc:D T Δ (graph c ts cv):=ds 1
    have dd:D T Δ (graph d ts dv):=ds 0
    have vv:= (scopeGuardValue p a b c d ts pv av bv cv dv dp da db dc dd).mp (weaken ok ext)
    have sc:=formulaScopeApply (h.weaken ext) pv av bv cv dv vv
    let H:=under T Δ
    have l:=satValue S p a b ts pv av bv dp da db
    have r:=satValue S p c d ts pv cv dv dp dc dd
    exact ⟨fun q=>r.mpr (mp (H.iff_mp sc) (l.mp q)),fun q=>l.mpr (mp (H.iff_mpr sc) (r.mp q))⟩
  constructor
  · intro q
    apply withGraphValues gs ts _
    intro Δ zs ext ds
    exact (branch ext zs ds).mp (weaken q ext)
  · intro q
    apply withGraphValues gs ts _
    intro Δ zs ext ds
    exact (branch ext zs ds).mpr (weaken q ext)

theorem computedSatShift {m : Nat} (S : Nat) (p a b : PR m) (ts : Fin m→Term) (v : Term) :
    D T Γ ((satCode S (shifted p) (shifted a) (shifted b)).compile (Fin.cases v ts)) ↔
    D T Γ ((satCode S p a b).compile ts) := by
  let f:=pair p (pair a b)
  let gs : Fin m→PR (m+1):=fun i=>.proj i.succ
  have e : composeInputs f gs=pair (shifted p) (pair (shifted a) (shifted b)):=by
    simp only [f,composeInputPair,shifted];rfl
  have r:=Relation.memComposeInputs (T:=T) (Γ:=Γ) f gs (Fin.cases v ts) ts S (fun _=>eqRefl _)
  rw [e] at r
  exact r

#print axioms computedScopeIff
#print axioms computedSatShift
end L2Logic.CodedOmega.Literal.L2Transfer
