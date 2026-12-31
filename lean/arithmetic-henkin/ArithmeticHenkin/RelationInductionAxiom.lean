import L2Logic.RelationFreshQuantifier
import L2Logic.PRRecWitnesses

/-! Literal arithmetic induction axiom for the actual Relation compiler.
Both premise and conclusion use its original graph-coded formulas;
alpha-normalization is only an internal proof step. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.PRRepresentation PALogic.PAControls
open PALogic.Spec.PA (Term)
open L2Logic.ACA0.Context
variable {T:Form→Prop}

theorem arithSubst (p:Form)(h:IsArith p)(x:Nat)(t:Term):IsArith (p.subst0 x t):=by
  induction p with
  | eq | lt | mem=>trivial
  | imp p q ih jh=>exact ⟨ih h.1,jh h.2⟩
  | neg p ih=>exact ih h
  | all1=>contradiction
  | all0 y p ih=>by_cases e:y=x <;> simp_all [L2.Form.subst0,IsArith]

theorem arithAlpha (p:Form)(h:IsArith p)(n:Nat):IsArith (alphaNormalize p n):=by
  induction p generalizing n with
  | eq | lt | mem=>trivial
  | imp p q ih jh=>exact ⟨ih h.1 _,jh h.2 _⟩
  | neg p ih=>exact ih h _
  | all1=>contradiction
  | all0 y p ih=>exact arithSubst _ (ih h _) y (.var n)

def stepF {m:Nat}(r:Relation (m+1))(ts:Fin m→Term):Form:=
  let x:=bound ts .zero
  .all0 x (.imp (r.compile (Fin.cases (.var x) ts))
    (r.compile (Fin.cases (.succ (.var x)) ts)))

theorem compiledInductionAxiom {m:Nat}(r:Relation (m+1))(ts:Fin m→Term):
    D T [r.compile (Fin.cases .zero ts),stepF r ts] ((Relation.all r).compile ts):=by
  let x:=bound ts .zero
  let args : Fin (m+1)→Term:=Fin.cases (.var x) ts
  let P:=r.compile args
  let A:=r.compile (Fin.cases .zero ts)
  let Q:=r.compile (Fin.cases (.succ (.var x)) ts)
  let E:=stepF r ts
  let Γ:=[A,E]
  let used:=x::(P.freeNumVars++boundNums P++A.freeNumVars++boundNums A++Q.freeNumVars++boundNums Q)
  let n:=freshVar used
  have low(v:Nat)(h:v∈used):v<n:=by unfold n freshVar;have:=le_maxVar h;omega
  have xn:x<n:=low x (by simp [used])
  have hp:NamesBelow P n:=by
    intro v h;apply low
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))))
  have ha:NamesBelow A n:=by
    intro v h;apply low
    rw [List.mem_append] at h
    rcases h with e|e
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ e))))
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ e)))
  have hq:NamesBelow Q n:=fun v h=>low v (by simp [used,Q,h])
  let N:=alphaNormalize P n
  have param(i:Fin m):x∉(ts i).vars:=fun h=>Nat.lt_irrefl _ (boundArg ts .zero i x h)
  have argsSub (t:Term):(fun i=>(args i).subst x t)=Fin.cases t ts:=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [args,Term.subst]
    · exact term_subst_of_not_mem _ _ _ (param j)
  have zeroEq:N.subst0 x .zero=alphaNormalize A n:=by
    have h:=compileSubstNorm r args x .zero n xn hp (by rw [argsSub];exact ha)
    rw [argsSub] at h;exact h
  have succEq:N.subst0 x (.succ (.var x))=alphaNormalize Q n:=by
    have h:=compileSubstNorm r args x (.succ (.var x)) n xn hp (by rw [argsSub];exact hq)
    rw [argsSub] at h;exact h
  have safe0:SafeSubst0 x .zero N:=safeTermNoBind _ _ _ (by simp [Term.vars])
  have safeS:SafeSubst0 x (.succ (.var x)) N:=safeTermNoBind _ _ _ (by
    intro v hv h
    have eq:v=x:=by simpa [Term.vars] using h
    have b:=alphaBound P n v hv
    omega)
  have xΓ:∀ f∈Γ,x∉f.freeNumVars:=by
    intro f hf hv
    simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · obtain ⟨i,hi⟩:=compile_numScope r (Fin.cases .zero ts) x hv
      revert hi
      exact Fin.cases (by simp [Term.vars]) (fun j=>param j) i
    · simp [E,stepF,x,Form.freeNumVars] at hv
  have base:D T Γ (N.subst0 x .zero):=by
    rw [zeroEq]
    exact mp (weaken (alphaSpec (T:=T) A n ha).2.1 (by simp)) (hyp (by simp [Γ]))
  have step:D T (Γ++[N]) (N.subst0 x (.succ (.var x))):=by
    rw [succEq]
    have root:D T (Γ++[N]) E:=hyp (by simp [Γ])
    have rule:D T (Γ++[N]) (.imp P Q):=all0Self root
    have p:D T (Γ++[N]) P:=mp (weaken (alphaSpec (T:=T) P n hp).2.2 (by simp)) (hyp (by simp [N]))
    exact mp (weaken (alphaSpec (T:=T) Q n hq).2.1 (by simp)) (mp rule p)
  have h:=induction (arithAlpha _ (compile_arith r args) n) safe0 safeS base step xΓ
  exact mp (weaken (allCongr x (alphaSpec (T:=T) P n hp).2.2) (by simp)) h

#print axioms compiledInductionAxiom
end L2Logic.Arithmetized.Relation
