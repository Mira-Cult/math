import L2Logic.RelationFreshQuantifier
import L2Logic.PRRecWitnesses

/-! Strong induction directly on relation-compiler outputs. All fresh
binders are computed by the caller-facing rule; original object arithmetic
induction is the only induction axiom used. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls Aperture.Bridge
open L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem compileStrongInductionAt {m : Nat} (r : Relation (m+1)) (ts : Fin m→Term) (x y : Nat)
    (xy:x≠y) (hx:∀ i,x∉(ts i).vars) (hy:∀ i,y∉(ts i).vars)
    (fx:∀ f∈Γ,x∉f.freeNumVars) (fy:∀ f∈Γ,y∉f.freeNumVars)
    (yb:y∉boundNums (r.compile (Fin.cases (.var x) ts)))
    (step : D T (Γ++[indPrefix x y (r.compile (Fin.cases (.var x) ts))])
      (r.compile (Fin.cases (.var y) ts))) :
    D T Γ ((Relation.all r).compile ts) := by
  let p:=r.compile (Fin.cases (.var x) ts)
  have ya : y∉p.freeNumVars := by
    intro h
    obtain ⟨i,hi⟩:=compile_numScope r (Fin.cases (.var x) ts) y h
    revert hi
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [Term.vars,eq_comm] using xy
    · exact hy j
  have sy : SafeSubst0 x (.var y) p:=safeVarOfNoBind x y p yb
  have ss : SafeSubst0 y (.succ (.var y)) p:=safeTermNoBind p y _ (by
    intro z hz hz'
    have e:z=y:=by simpa [Term.vars] using hz'
    exact yb (e ▸ hz))
  have sub : (fun i : Fin (m+1)=>Term.subst (Fin.cases (motive:=fun _=>Term) (Term.var x) ts i) x (.var y))=Fin.cases (Term.var y) ts := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [Term.subst]
    · exact term_subst_of_not_mem _ _ _ (hx j)
  have step' : D T (Γ++[indPrefix x y p]) (p.subst0 x (.var y)) := by
    apply (compileSubstDerives r (Fin.cases (.var x) ts) x (.var y) sy).mpr
    rw [sub]
    exact step
  have prog:=gen0 (introImp step') fy
  have wf:=strongInduction xy (compile_arith r _) ya fy fx sy ss prog
  have d : D T Γ (r.compile (Fin.cases (.var y) ts)) := by
    have e:= (compileSubstDerives r (Fin.cases (.var x) ts) x (.var y) sy).mp (all0Self wf)
    rwa [sub] at e
  exact (compileAllRename r ts y hy).mp (gen0 d fy)

theorem compileStrongInduction {m : Nat} (r : Relation (m+1)) (ts : Fin m→Term)
    (avoid : List Nat)
    (step : ∀ x y,x≠y→x∉avoid→y∉avoid→
      (∀ i,x∉(ts i).vars)→(∀ i,y∉(ts i).vars)→
      (∀ f∈Γ,x∉f.freeNumVars)→(∀ f∈Γ,y∉f.freeNumVars)→
      D T (Γ++[indPrefix x y (r.compile (Fin.cases (.var x) ts))]) (r.compile (Fin.cases (.var y) ts))) :
    D T Γ ((Relation.all r).compile ts) := by
  let used:=avoid++(List.ofFn ts).flatMap Term.vars++Γ.flatMap L2.Form.freeNumVars
  let x:=freshVar used
  let p:=r.compile (Fin.cases (.var x) ts)
  let used2:=x::(used++boundNums p)
  let y:=freshVar used2
  have xf : x∉used:=freshVar_not_mem used
  have yf : y∉used2:=freshVar_not_mem used2
  have yf' : y∉used:=fun h=>yf (by simp [used2,h])
  have xy : x≠y:=fun h=>yf (by simp [used2,h])
  have ax : x∉avoid:=fun h=>xf (by simp [used,h])
  have ay : y∉avoid:=fun h=>yf' (by simp [used,h])
  have argFresh (z : Nat) (h:z∉used) (i:Fin m) : z∉(ts i).vars := by
    intro e
    apply h
    have q:z∈(List.ofFn ts).flatMap Term.vars:=List.mem_flatMap.mpr ⟨ts i,List.mem_ofFn.mpr ⟨i,rfl⟩,e⟩
    simp [used,q]
  have ctxFresh (z : Nat) (h:z∉used) (f:L2.Form) (hf:f∈Γ) : z∉f.freeNumVars := by
    intro e
    apply h
    have q:z∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨f,hf,e⟩
    simp [used,q]
  apply compileStrongInductionAt r ts x y xy (argFresh x xf) (argFresh y yf') (ctxFresh x xf) (ctxFresh y yf')
  · intro h;exact yf (by simp [used2,p,h])
  · exact step x y xy ax ay (argFresh x xf) (argFresh y yf') (ctxFresh x xf) (ctxFresh y yf')

#print axioms compileStrongInductionAt
#print axioms compileStrongInduction
end L2Logic.Arithmetized.Relation
