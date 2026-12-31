import L2Logic.RelationInduction
import L2Logic.RelationExistential

/-! Continuation-style least numerical witness elimination for compiled
arithmetical relations. The implementation is an actual use of the
object induction axiom. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem withLeastRelationWitness {m:Nat}(r:Relation (m+1))(ts:Fin m→Term)(goal:L2Logic.L2.Form)
    (d:D T Γ ((Relation.ex r).compile ts))(avoid:List Nat)
    (branch:∀ (Δ:List L2Logic.L2.Form) x y, x≠y→x∉avoid→y∉avoid→
      (∀ i,x∉(ts i).vars)→(∀ i,y∉(ts i).vars)→(∀ f∈Γ,f∈Δ)→
      D T Δ (r.compile (Fin.cases (.var y) ts))→
      D T Δ (indPrefix x y (.neg (r.compile (Fin.cases (.var x) ts))))→D T Δ goal):
    D T Γ goal:=by
  let H:=under T Γ
  apply mp (H.clavius goal)
  apply introImp
  let Δ:=Γ++[.neg goal]
  have ext:∀ f∈Γ,f∈Δ:=fun f h=>List.mem_append_left _ h
  have negAll:D T Δ ((Relation.all (.neg r)).compile ts):=by
    apply Relation.compileStrongInduction (.neg r) ts avoid
    intro x y xy ax ay hx hy _ _
    let P:=indPrefix x y (.neg (r.compile (Fin.cases (.var x) ts)))
    let Q:=r.compile (Fin.cases (.var y) ts)
    let Ξ:=Δ++[P]
    let Ω:=Ξ++[Q]
    have ex1:∀ f∈Δ,f∈Ξ:=fun f h=>List.mem_append_left _ h
    have ex2:∀ f∈Ξ,f∈Ω:=fun f h=>List.mem_append_left _ h
    have pp:D T Ω P:=hyp (by simp [Ω,Ξ])
    have qq:D T Ω Q:=hyp (by simp [Ω])
    have out:=branch Ω x y xy ax ay hx hy (fun f h=>ex2 f (ex1 f (ext f h))) qq pp
    have contra:D T Ξ (.imp (.neg goal) (.neg Q)):=(under T Ξ).contrapos (introImp out)
    exact mp contra (hyp (by simp [Δ]))
  have no:D T Δ (.neg ((Relation.all (.neg r)).compile ts)):=weaken d ext
  exact mp (mp ((under T Δ).ex_falso _ _) no) negAll

#print axioms withLeastRelationWitness
end L2Logic.Arithmetized.Relation
