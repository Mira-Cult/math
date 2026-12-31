import PRAL2BridgeMathlib436.LiteralFormulaScopeInduction
import PRAL2BridgeMathlib436.LiteralFormulaScopeMem

/-! Apply the actual internal scope induction hypothesis at a strictly
smaller raw formula code and arbitrary computed assignment words. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem scopeChildFromPrefix {k : Nat} (S x y : Nat) (xy:x≠y)
    (pref : D T Γ (indPrefix x y ((scopePredicate S).compile (scopeOne (.var x)))))
    (child a b c d parent : PR k) (ts : Fin k→Term)
    (parentVal : D T Γ (graph parent ts (.var y)))
    (descentGuard : PR k) (descent : D T Γ (graph descentGuard ts (.num 1)))
    (less : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin k→M,
      eval descentGuard xs=O → eval child xs<ₚeval parent xs)
    (ok : D T Γ (graph (scopeGuard child a b c d) ts (.num 1))) :
    D T Γ ((satCode S child a b).compile ts) ↔ D T Γ ((satCode S child c d).compile ts) := by
  let P:=((scopePredicate S).compile (scopeOne (.var x)))
  have branch {Δ : List L2.Form} (ext : ∀ f∈Γ,f∈Δ) (z : Nat) (hz:z∉boundNums P)
      (dz:D T Δ (graph child ts (.var z))) (vals : Fin 4→Term)
      (ds : ∀ i,D T Δ (graph ((Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0))) : Fin 4→PR k) i) ts (vals i))) :
      D T Δ ((satCode S child a b).compile ts) ↔ D T Δ ((satCode S child c d).compile ts) := by
    let H:=under T Δ
    have lt:=graphConditionalLtValues descentGuard child parent less ts (.var z) (.var y) (weaken descent ext) dz (weaken parentVal ext)
    have pd:=scopePrefixElim S x y z xy (weaken pref ext) hz lt
    have dg: D T Δ (graph scopeMain (scopeArgs (.var z) (vals 0) (vals 1) (vals 2) (vals 3)) (.num 1)):=
      (scopeGuardValue child a b c d ts (.var z) (vals 0) (vals 1) (vals 2) (vals 3) dz (ds 0) (ds 1) (ds 2) (ds 3)).mp (weaken ok ext)
    have res:=scopePredicateElim S (.var z) (vals 0) (vals 1) (vals 2) (vals 3) pd dg
    have l:=satValue S child a b ts (.var z) (vals 0) (vals 1) dz (ds 0) (ds 1)
    have r:=satValue S child c d ts (.var z) (vals 2) (vals 3) dz (ds 2) (ds 3)
    exact ⟨fun h=>r.mpr (mp (H.iff_mp res) (l.mp h)),fun h=>l.mpr (mp (H.iff_mpr res) (r.mp h))⟩
  let gs : Fin 4→PR k:=Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0)))
  constructor
  · intro h
    apply withGraphValue child ts _ (boundNums P)
    intro z hz dz
    let Δ:=Γ++[graph child ts (.var z)]
    apply withGraphValues gs ts _
    intro E vals ext ds
    have ext' : ∀ f∈Γ,f∈E:=fun f h=>ext _ (List.mem_append_left _ h)
    exact (branch ext' z hz (weaken dz ext) vals ds).mp (weaken h ext')
  · intro h
    apply withGraphValue child ts _ (boundNums P)
    intro z hz dz
    let Δ:=Γ++[graph child ts (.var z)]
    apply withGraphValues gs ts _
    intro E vals ext ds
    have ext' : ∀ f∈Γ,f∈E:=fun f h=>ext _ (List.mem_append_left _ h)
    exact (branch ext' z hz (weaken dz ext) vals ds).mpr (weaken h ext')

#print axioms scopeChildFromPrefix
end L2Logic.CodedOmega.Literal.L2Transfer
