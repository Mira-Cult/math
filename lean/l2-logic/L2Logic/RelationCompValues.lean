import L2Logic.RelationMembership

/-! Ordinary PR composition under a membership relation, with actual
source graph-values of each input. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge L2Logic.ACA0.Context
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem memCompValues {m k:Nat}(p:PR k)(gs:Fin k→PR m)(ts:Fin m→Term)(us:Fin k→Term)(X:Nat)
    (ds:∀ i,D T Γ (graph (gs i) ts (us i))):
    D T Γ ((Relation.mem X (.comp p gs)).compile ts)↔D T Γ ((Relation.mem X p).compile us):=by
  constructor
  · intro d
    apply withGraphValue p us _ []
    intro y _ g
    let Δ:=Γ++[graph p us (.var y)]
    have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
    have gc:=(graphCompValues p gs ts us (.var y) (fun i=>weaken (ds i) ext)).mpr g
    exact (memCompileValue p us X (.var y) g).mpr ((memCompileValue (.comp p gs) ts X (.var y) gc).mp (weaken d ext))
  · intro d
    apply withGraphValue p us _ []
    intro y _ g
    let Δ:=Γ++[graph p us (.var y)]
    have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
    have gc:=(graphCompValues p gs ts us (.var y) (fun i=>weaken (ds i) ext)).mpr g
    exact (memCompileValue (.comp p gs) ts X (.var y) gc).mpr ((memCompileValue p us X (.var y) g).mp (weaken d ext))

#print axioms memCompValues
end L2Logic.Arithmetized.Relation
