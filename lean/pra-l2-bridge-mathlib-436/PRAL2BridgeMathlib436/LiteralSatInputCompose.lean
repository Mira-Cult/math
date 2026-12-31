import PRAL2BridgeMathlib436.LiteralScopeFromModel
import L2Logic.RelationCompValues

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem memProgramCongr {m:Nat}(X:Nat)(p q:PR m)(ts:Fin m→Term)
    (law:∀ (M:Type)[Ops M][Model M],∀ xs:Fin m→M,eval p xs=eval q xs):
    D T Γ ((Relation.mem X p).compile ts)↔D T Γ ((Relation.mem X q).compile ts):=by
  constructor
  · intro d
    apply withGraphValue p ts _ []
    intro u _ up
    let Δ:=Γ++[graph p ts (.var u)]
    have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
    have uq:=(graphFromModelEquality p q law ts (.var u)).mp up
    exact (memCompileValue q ts X (.var u) uq).mpr ((memCompileValue p ts X (.var u) up).mp (weaken d ext))
  · intro d
    apply withGraphValue p ts _ []
    intro u _ up
    let Δ:=Γ++[graph p ts (.var u)]
    have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
    have uq:=(graphFromModelEquality p q law ts (.var u)).mp up
    exact (memCompileValue p ts X (.var u) up).mpr ((memCompileValue q ts X (.var u) uq).mp (weaken d ext))

theorem satInputCompose {m k:Nat}(S:Nat)(p a b:PR k)(gs:Fin k→PR m)(ts:Fin m→Term)(us:Fin k→Term)
    (ds:∀ i,D T Γ (graph (gs i) ts (us i))):
    D T Γ ((satCode S (.comp p gs) (.comp a gs) (.comp b gs)).compile ts)↔
      D T Γ ((satCode S p a b).compile us):=by
  let P:=Aperture.Code.pair p (Aperture.Code.pair a b)
  let Q:=Aperture.Code.pair (.comp p gs) (Aperture.Code.pair (.comp a gs) (.comp b gs))
  change D T Γ ((Relation.mem S Q).compile ts)↔D T Γ ((Relation.mem S P).compile us)
  apply (memProgramCongr S Q (.comp P gs) ts ?_).trans
  · exact memCompValues P gs ts us S ds
  · intro M _ _ xs
    simp only [P,Q,Equations.comp,pairE]

#print axioms memProgramCongr
#print axioms satInputCompose
end L2Logic.CodedOmega.Literal.L2Transfer
