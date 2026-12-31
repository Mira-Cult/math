import L2Logic.RelationInduction

/-! Object arithmetic induction for all compiled numerical relations,
without needing to guess which variable names the graph compiler chose. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls Aperture.Bridge
open L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem alphaEnvPreservesArith (p : L2.Form) (env : Nat→Term) (n : Nat) (h : IsArith p) :
    IsArith (alphaEnv env p n) := by
  induction p generalizing env n with
  | eq _ _=>trivial
  | lt _ _=>trivial
  | mem _ _=>trivial
  | imp p q ih jh=>exact ⟨ih env n h.1,jh env n h.2⟩
  | neg p ih=>exact ih env n h
  | all1 _ _=>exact False.elim h
  | all0 x p ih=>exact ih (updateEnv env x (.var n)) (n+1) h

theorem compileInductionAt {m : Nat} (r : Relation (m+1)) (ts : Fin m→Term) (x : Nat)
    (hx:∀ i,x∉(ts i).vars) (fresh:∀ f∈Γ,x∉f.freeNumVars)
    (base:D T Γ (r.compile (Fin.cases .zero ts)))
    (step:D T (Γ++[r.compile (Fin.cases (.var x) ts)]) (r.compile (Fin.cases (.succ (.var x)) ts))) :
    D T Γ ((Relation.all r).compile ts) := by
  let P:=r.compile (Fin.cases (.var x) ts)
  let Z:=r.compile (Fin.cases .zero ts)
  let S:=r.compile (Fin.cases (.succ (.var x)) ts)
  let used:=x::(P.freeNumVars++boundNums P++Z.freeNumVars++boundNums Z++S.freeNumVars++boundNums S)
  let n:=freshVar used
  have low (v : Nat) (h : v∈used) : v<n:=by
    unfold n freshVar; have :=le_maxVar h; omega
  have xn : x<n:=low x (by simp [used])
  have hp : NamesBelow P n:=by intro v h;apply low;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hz : NamesBelow Z n:=by intro v h;apply low;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hs : NamesBelow S n:=by intro v h;apply low;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have sub (t:Term) : (fun i=>Term.subst (Fin.cases (Term.var x) ts i) x t)=Fin.cases t ts:=by
    funext i
    refine Fin.cases (by simp [Term.subst]) (fun j=>term_subst_of_not_mem _ _ _ (hx j)) i
  let Q:=alphaNormalize P n
  have eqZ : Q.subst0 x .zero=alphaNormalize Z n:=by
    have e:=compileSubstNorm r (Fin.cases (Term.var x) ts) x .zero n xn hp (by rw [sub];exact hz)
    rwa [sub] at e
  have eqS : Q.subst0 x (.succ (.var x))=alphaNormalize S n:=by
    have e:=compileSubstNorm r (Fin.cases (Term.var x) ts) x (.succ (.var x)) n xn hp (by rw [sub];exact hs)
    rwa [sub] at e
  obtain ⟨_,_,qToP⟩:=alphaSpec (T:=T) P n hp
  obtain ⟨_,zToQ,_⟩:=alphaSpec (T:=T) Z n hz
  obtain ⟨_,sToQ,_⟩:=alphaSpec (T:=T) S n hs
  have b : D T Γ (Q.subst0 x .zero):=by rw [eqZ];exact mp (weaken zToQ (by simp)) base
  have next : D T (Γ++[Q]) (Q.subst0 x (.succ (.var x))) := by
    have old : D T (Γ++[Q]) P:=mp (weaken qToP (by simp)) (hyp (by simp [Q]))
    have new : D T (Γ++[Q]) S:=mp (weaken (introImp step) (fun f h=>List.mem_append_left _ h)) old
    rw [eqS]
    exact mp (weaken sToQ (by simp)) new
  have arith : IsArith Q:=by
    unfold Q
    rw [←alphaEnvIdentity _ _ hp]
    exact alphaEnvPreservesArith P Term.var n (compile_arith r _)
  have all : D T Γ (.all0 x Q):=induction arith
    (alphaSafeBelow P n x .zero (by simp [Term.vars]))
    (alphaSafeBelow P n x (.succ (.var x)) (by
      intro v hv
      have e:v=x:=by simpa [Term.vars] using hv
      exact e.symm ▸ xn))
    b next fresh
  have pred:D T Γ P:=mp (weaken qToP (by simp)) (all0Self all)
  exact (compileAllRename r ts x hx).mp (gen0 pred fresh)

theorem compileInduction {m : Nat} (r : Relation (m+1)) (ts : Fin m→Term)
    (base:D T Γ (r.compile (Fin.cases .zero ts)))
    (step:∀ x,(∀ i,x∉(ts i).vars)→(∀ f∈Γ,x∉f.freeNumVars)→
      D T (Γ++[r.compile (Fin.cases (.var x) ts)]) (r.compile (Fin.cases (.succ (.var x)) ts))) :
    D T Γ ((Relation.all r).compile ts) := by
  let used:=(List.ofFn ts).flatMap Term.vars++Γ.flatMap L2.Form.freeNumVars
  let x:=freshVar used
  have fresh:x∉used:=freshVar_not_mem used
  have argFresh (i:Fin m) : x∉(ts i).vars:=by
    intro e
    apply fresh
    have q:x∈(List.ofFn ts).flatMap Term.vars:=List.mem_flatMap.mpr ⟨ts i,List.mem_ofFn.mpr ⟨i,rfl⟩,e⟩
    simp [used,q]
  have ctxFresh (f:L2.Form) (hf:f∈Γ) : x∉f.freeNumVars:=by
    intro e
    apply fresh
    have q:x∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨f,hf,e⟩
    simp [used,q]
  exact compileInductionAt r ts x argFresh ctxFresh base (step x argFresh ctxFresh)

#print axioms compileInduction
end L2Logic.Arithmetized.Relation
