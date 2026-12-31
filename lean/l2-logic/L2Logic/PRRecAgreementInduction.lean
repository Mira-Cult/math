import L2Logic.PRRecAgreementStep

/-! Literal arithmetic induction proves agreement of all finite
recursion trace values, including nonstandard internal trace lengths. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context.RecFrame
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem agreeAtStage {F : RecFrame} {A : AgreementData} (ready : F.Ready) (ar : A.Ready)
    (sc : AgreementScope F A) (fn : FrameFunctional T F)
    (fr : ∀ p∈Γ,A.r∉p.freeNumVars) (fs : ∀ p∈Γ,A.s∉p.freeNumVars)
    (st : StateProof T Γ F A.b A.c A.k) (st' : StateProof T Γ F A.b' A.c' A.k)
    {i : Term} (ri : A.r∉i.vars) (si : A.s∉i.vars) (i11 : 11∉i.vars) :
    D T Γ (A.invariant i) := by
  let used:=11::A.r::A.s::(A.params++F.witnessAvoid++Γ.flatMap L2.Form.freeNumVars)
  let x:=freshVar used
  have fresh : x∉used:=freshVar_not_mem used
  have fx : x∉11::A.r::A.s::A.params := by
    intro h
    have e : 11::A.r::A.s::(A.params++F.witnessAvoid++Γ.flatMap L2.Form.freeNumVars)=
        (11::A.r::A.s::A.params)++F.witnessAvoid++Γ.flatMap L2.Form.freeNumVars := by simp [List.append_assoc]
    exact fresh (by
      change x∈11::A.r::A.s::(A.params++F.witnessAvoid++Γ.flatMap L2.Form.freeNumVars)
      rw [e]
      exact List.mem_append_left _ (List.mem_append_left _ h))
  have cx := witnessVar F (x:=x) (fun h=>fresh (by simp [used,h]))
  have xr : A.r∉(Term.var x).vars := by
    have ne : A.r≠x:=fun e=>fresh (by simp [used,e])
    simp [Term.vars,ne]
  have xs : A.s∉(Term.var x).vars := by
    have ne : A.s≠x:=fun e=>fresh (by simp [used,e])
    simp [Term.vars,ne]
  let p:=A.invariant (.var x)
  have b : D T Γ (p.subst0 x .zero) := by
    rw [A.stageSub fx]
    exact agreeBase ready ar sc fn fr fs st st'
  have step : D T (Γ++[p]) (p.subst0 x (.succ (.var x))) := by
    rw [A.stageSub fx]
    have fp:=A.invariantFreeRS ar (.var x) xr xs
    have fr' : ∀ q∈Γ++[p],A.r∉q.freeNumVars := by
      intro q h
      rcases List.mem_append.mp h with h|h
      · exact fr q h
      · have e : q=p:=by simpa using h
        subst q; exact fp.1
    have fs' : ∀ q∈Γ++[p],A.s∉q.freeNumVars := by
      intro q h
      rcases List.mem_append.mp h with h|h
      · exact fs q h
      · have e : q=p:=by simpa using h
        subst q; exact fp.2
    exact agreeStep ready ar sc fn cx xr xs fr' fs' (st.weaken (fun f h=>List.mem_append_left _ h))
      (st'.weaken (fun f h=>List.mem_append_left _ h)) (hyp (by simp [p]))
  have fΓ : ∀ q∈Γ,x∉q.freeNumVars := by
    intro q hq hx
    have e : x∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨q,hq,hx⟩
    exact fresh (by simp [used,e])
  have all : D T Γ (.all0 x p) := induction (A.arith _)
    (A.stageSafe (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
    (A.stageSafe xr xs (no11 cx.1)) b step fΓ
  have h := all0Elim all i (A.stageSafe ri si i11)
  rwa [A.stageSub fx] at h

theorem traceValueEq {F : RecFrame} (ready : F.Ready) (fn : FrameFunctional T F)
    {b c b' c' k i u v : Term}
    (hb : F.Clean b) (hc : F.Clean c) (hb' : F.Clean b') (hc' : F.Clean c')
    (hk : F.SlotClean k) (hi : F.WitnessClean i) (hu : F.WitnessClean u) (hv : F.WitnessClean v)
    (st : StateProof T Γ F b c k) (st' : StateProof T Γ F b' c' k)
    (lt : D T Γ (.lt i (.succ k))) (d : D T Γ (betaL2 b c i u)) (e : D T Γ (betaL2 b' c' i v)) :
    D T Γ (.eq u v) := by
  let params:=b.vars++c.vars++b'.vars++c'.vars++k.vars
  let used:=11::(params++i.vars++u.vars++v.vars++F.witnessAvoid++Γ.flatMap L2.Form.freeNumVars)
  let r:=freshVar used
  let s:=r+1
  have f (x : Nat) (h : r≤x) : x∉used := by
    intro e
    have :=le_maxVar e
    change maxVar used+1≤x at h
    omega
  have fr:=f r (Nat.le_refl _)
  have fs:=f s (by unfold s; omega)
  let A : AgreementData:=⟨b,c,b',c',k,r,s⟩
  have ar : A.Ready := by
    refine ⟨by unfold A s; simp,?_,?_,?_,?_⟩
    · intro e; change r=11 at e; exact fr (by simp [used,e])
    · intro e; change s=11 at e; exact fs (by simp [used,e])
    · intro e; change r∈params at e; exact fr (by simp [used,e])
    · intro e; change s∈params at e; exact fs (by simp [used,e])
  have cr : F.WitnessClean (.var A.r):=witnessVar F (fun h=>fr (by simp [A,used,h]))
  have cs : F.WitnessClean (.var A.s):=witnessVar F (fun h=>fs (by simp [A,used,h]))
  have sc : AgreementScope F A:=⟨hb,hc,hb',hc',hk,cr,cs⟩
  have fr' : ∀ p∈Γ,A.r∉p.freeNumVars := by
    intro p hp h
    have e : r∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨p,hp,h⟩
    exact fr (by simp [used,e])
  have fs' : ∀ p∈Γ,A.s∉p.freeNumVars := by
    intro p hp h
    have e : s∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨p,hp,h⟩
    exact fs (by simp [used,e])
  have ri : A.r∉i.vars:=fun h=>fr (by simp [A,used,h])
  have si : A.s∉i.vars:=fun h=>fs (by simp [A,used,h])
  have su : A.s∉u.vars:=fun h=>fs (by simp [A,used,h])
  have h := agreeAtStage ready ar sc fn fr' fs' st st' ri si (no11 hi.1)
  exact A.atIndex ar ri si (no11 hu.1) (no11 hv.1) su h lt d e

#print axioms agreeAtStage
#print axioms traceValueEq
end L2Logic.ACA0.Context.RecFrame
