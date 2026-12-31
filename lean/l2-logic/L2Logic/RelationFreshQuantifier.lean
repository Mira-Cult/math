import L2Logic.RelationObjectRules

/-! Fresh-variable generalization of the literal relation compiler
even when its internal numerical binder occurs in the context. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open L2Logic.ACA0.Context
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem compileAllRename {m : Nat} (r : Relation (m+1)) (ts : Fin m→Term) (y : Nat)
    (hy : ∀ i,y∉(ts i).vars) :
    D T Γ (.all0 y (r.compile (Fin.cases (.var y) ts))) ↔ D T Γ ((Relation.all r).compile ts) := by
  let z:=bound ts .zero
  let P:=L2.Form.all0 y (r.compile (Fin.cases (.var y) ts))
  let Q:=(Relation.all r).compile ts
  let used:=P.freeNumVars++boundNums P++Q.freeNumVars++boundNums Q
  let n:=freshVar used
  have low (v : Nat) (h : v∈used) : v<n:=by unfold n freshVar; have :=le_maxVar h; omega
  have hp : NamesBelow P n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hq : NamesBelow Q n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have eq : alphaNormalize P n=alphaNormalize Q n := by
    rw [← alphaEnvIdentity _ _ hp,← alphaEnvIdentity _ _ hq]
    change L2.Form.all0 n (alphaEnv (updateEnv Term.var y (.var n)) (r.compile (Fin.cases (.var y) ts)) (n+1))=
      L2.Form.all0 n (alphaEnv (updateEnv Term.var z (.var n)) (r.compile (Fin.cases (.var z) ts)) (n+1))
    apply congrArg (L2.Form.all0 n)
    apply compileAlphaRel
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [renameTerm,updateEnv]
    · have hz : z∉(ts j).vars:=fun h=>Nat.lt_irrefl _ (boundArg ts .zero j z h)
      change renameTerm (updateEnv Term.var y (.var n)) (ts j)=renameTerm (updateEnv Term.var z (.var n)) (ts j)
      apply renameTermCongr
      intro v hv
      have vy : v≠y:=fun e=>hy j (e ▸ hv)
      have vz : v≠z:=fun e=>hz (e ▸ hv)
      simp [updateEnv,vy,vz]
  exact ⟨alphaTransport hp hq eq,alphaTransport hq hp eq.symm⟩

theorem allCompileIntroFresh {m : Nat} (r : Relation (m+1)) (ts : Fin m→Term) (avoid : List Nat)
    (branch : ∀ y,y∉avoid→(∀ i,y∉(ts i).vars)→
      (∀ f∈Γ,y∉f.freeNumVars)→D T Γ (r.compile (Fin.cases (.var y) ts))) :
    D T Γ ((Relation.all r).compile ts) := by
  let used:=avoid++(List.ofFn ts).flatMap Term.vars++Γ.flatMap L2.Form.freeNumVars
  let y:=freshVar used
  have f : y∉used:=freshVar_not_mem used
  have hy : y∉avoid:=fun h=>f (by simp [used,h])
  have ht (i : Fin m) : y∉(ts i).vars:=by
    intro h
    have e : y∈(List.ofFn ts).flatMap Term.vars:=List.mem_flatMap.mpr ⟨ts i,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩
    exact f (by simp [used,e])
  have hΓ (q : L2.Form) (hq : q∈Γ) : y∉q.freeNumVars:=by
    intro h
    have e : y∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨q,hq,h⟩
    exact f (by simp [used,e])
  exact (compileAllRename r ts y ht).mp (gen0 (branch y hy ht hΓ) hΓ)

#print axioms allCompileIntroFresh
end L2Logic.Arithmetized.Relation
