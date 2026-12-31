import PRAL2BridgeMathlib436.LiteralSubstitutionPredicate

/-! Apply the literal semantic substitution induction hypothesis at
the actual smaller raw formula code. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem subChildFromPrefix {k : Nat} (S : Nat) (num : Bool) (X Y : Nat) (xy:X≠Y)
    (pref:D T Γ (indPrefix X Y ((subPredicate S num).compile (scopeOne (.var X)))))
    (child x t a b parent : PR k) (ts : Fin k→Term)
    (parentVal:D T Γ (graph parent ts (.var Y)))
    (descentGuard : PR k) (descent:D T Γ (graph descentGuard ts (.num 1)))
    (less : ∀ (M : Type) [Ops M] [Model M],∀ xs : Fin k→M,
      eval descentGuard xs=O→eval child xs<ₚeval parent xs)
    (ok:D T Γ (graph (subGuard num child x t) ts (.num 1))) :
    D T Γ ((satCode S (subResult num child x t) a b).compile ts) ↔
      D T Γ ((satCode S child (subAProg num x t a) (subBProg num x t b)).compile ts) := by
  let P:=((subPredicate S num).compile (scopeOne (.var X)))
  let gs : Fin 4→PR k:=Fin.cases b (Fin.cases a (Fin.cases t (Fin.cases x Fin.elim0)))
  have branch {Δ : List L2.Form} (ext:∀ f∈Γ,f∈Δ) (z : Nat) (hz:z∉boundNums P)
    (dz:D T Δ (graph child ts (.var z))) (vals:Fin 4→Term) (ds:∀ i,D T Δ (graph (gs i) ts (vals i))) :
      D T Δ ((satCode S (subResult num child x t) a b).compile ts) ↔
        D T Δ ((satCode S child (subAProg num x t a) (subBProg num x t b)).compile ts) := by
    let xv:=vals 3;let tv:=vals 2;let av:=vals 1;let bv:=vals 0
    have lt:=graphConditionalLtValues descentGuard child parent less ts (.var z) (.var Y) (weaken descent ext) dz (weaken parentVal ext)
    have pd:=subPrefixElim S num X Y z xy (weaken pref ext) hz lt
    have dg:= (subGuardValue num child x t a b ts (.var z) xv tv av bv dz (ds 3) (ds 2) (ds 1) (ds 0)).mp (weaken ok ext)
    have res:=subPredicateElim S num (.var z) xv tv av bv pd dg
    let zs:=subArgs (.var z) xv tv av bv
    have d5:∀ i,D T Δ (graph (subPrograms child x t a b i) ts (zs i)):=by
      intro i
      refine Fin.cases (ds 0) (fun j=>Fin.cases (ds 1) (fun k=>Fin.cases (ds 2) (fun l=>Fin.cases (ds 3) (fun n=>Fin.cases dz (fun r=>Fin.elim0 r) n) l) k) j) i
    have l:=subReadLeft S num child x t a b ts zs d5
    have r:=subReadRight S num child x t a b ts zs d5
    let H:=under T Δ
    exact ⟨fun q=>r.mpr (mp (H.iff_mp res) (l.mp q)),fun q=>l.mpr (mp (H.iff_mpr res) (r.mp q))⟩
  constructor
  · intro h
    apply withGraphValue child ts _ (boundNums P)
    intro z hz dz
    apply withGraphValues gs ts _
    intro Δ vals ext ds
    have ex:∀ f∈Γ,f∈Δ:=fun f hf=>ext _ (List.mem_append_left _ hf)
    exact (branch ex z hz (weaken dz ext) vals ds).mp (weaken h ex)
  · intro h
    apply withGraphValue child ts _ (boundNums P)
    intro z hz dz
    apply withGraphValues gs ts _
    intro Δ vals ext ds
    have ex:∀ f∈Γ,f∈Δ:=fun f hf=>ext _ (List.mem_append_left _ hf)
    exact (branch ex z hz (weaken dz ext) vals ds).mpr (weaken h ex)

#print axioms subChildFromPrefix
end L2Logic.CodedOmega.Literal.L2Transfer
