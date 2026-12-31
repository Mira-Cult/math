import L2Logic.RelationFreshQuantifier

/-! Introduction and fresh elimination for the numerical existential
in the original arithmetized relation compiler. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def existsR {m : Nat} (r : Relation (m+1)) : Relation m := .neg (.all (.neg r))

theorem existsCompileIntro {m : Nat} (r:Relation (m+1)) (ts:Fin m→Term) (v:Term)
    (d:D T Γ (r.compile (Fin.cases v ts))) : D T Γ ((existsR r).compile ts) := by
  let P := (Relation.all (.neg r)).compile ts
  let Q := r.compile (Fin.cases v ts)
  let H:=under T Γ
  have imp : D T Γ (.imp P (.neg Q)) := by
    apply introImp
    exact allCompileElim (.neg r) ts v (hyp (by simp [P]))
  exact mp (H.contrapos imp) (mp (H.dni Q) d)

theorem existsCompileElimFresh {m : Nat} (r:Relation (m+1)) (ts:Fin m→Term) (goal:L2.Form)
    (d:D T Γ ((existsR r).compile ts)) (avoid:List Nat)
    (branch:∀ y,y∉avoid→(∀ i,y∉(ts i).vars)→(∀ f∈Γ,y∉f.freeNumVars)→y∉goal.freeNumVars→
      D T (Γ++[r.compile (Fin.cases (.var y) ts)]) goal) : D T Γ goal := by
  let H:=under T Γ
  let P := (Relation.all (.neg r)).compile ts
  have imp : D T Γ (.imp (.neg goal) P) := by
    apply introImp
    apply allCompileIntroFresh (.neg r) ts avoid
    intro y hy ht hc
    have fresh : ∀ f∈Γ,y∉f.freeNumVars:=fun f hf=>hc f (List.mem_append_left _ hf)
    have fg:y∉goal.freeNumVars:=hc (.neg goal) (by simp)
    have c:=H.contrapos (introImp (branch y hy ht fresh fg))
    exact mp (weaken c (fun f hf=>List.mem_append_left _ hf)) ((hyp (List.mem_append_right _ (List.mem_singleton_self _))) : D T (Γ++[.neg goal]) (.neg goal))
  exact mp (H.dne goal) (mp (H.contrapos imp) d)

#print axioms existsCompileIntro
#print axioms existsCompileElimFresh
end L2Logic.Arithmetized.Relation
