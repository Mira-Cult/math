import L2Logic.BetaUnique
import L2Logic.ArithmeticModWitness

/-! Exact conversion between the original beta predicate and signed
modular congruence, with arithmetic remainder bounds. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}
local infixl:65 " +ₜ " => Term.add
local infixl:70 " *ₜ " => Term.mul

def betaMod (c i : Term) : Term := .add (.num 1) (betaProduct c i)

theorem betaModEq (c i : Term) : D T Γ (.eq (betaMod c i) (.succ (betaProduct c i))) :=
  eqTrans (liftPA (succ_add .zero (betaProduct c i))) (congrSucc (liftPA (zero_add (betaProduct c i))))

theorem withBetaCong {b c i v : Term} {goal : L2.Form}
    (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉i.vars) (hv : 11∉v.vars)
    (freshΓ : ∀ f∈Γ,11∉f.freeNumVars)
    (proof : D T Γ (betaL2 b c i v))
    (branch : ∀ q, q≠11 → 11∉(divBody b (.succ (betaProduct c i)) (.var q) v).freeNumVars →
      Congruence T (Γ++[divBody b (.succ (betaProduct c i)) (.var q) v]) (betaMod c i) b v →
      D T (Γ++[divBody b (.succ (betaProduct c i)) (.var q) v]) (.lt v (betaMod c i)) →
      D T (Γ++[divBody b (.succ (betaProduct c i)) (.var q) v]) goal) : D T Γ goal := by
  apply withBetaDiv hb hc hi hv freshΓ proof
  intro q hq fq
  let m:=Term.succ (betaProduct c i)
  let Δ:=Γ++[divBody b m (.var q) v]
  let H:=under T Δ
  have d : D T Δ (divBody b m (.var q) v):=hyp (by simp [Δ])
  have e : D T Δ (.eq b (Term.var q *ₜ m +ₜ v)) := H.mp (H.and_left _ _) d
  have lt : D T Δ (.lt v m) := H.mp (H.and_right _ _) d
  have e0 : D T Δ (.eq (b +ₜ m *ₜ .zero) b) :=
    Polynomial.ring (.var 0 +ₜ .var 1 *ₜ .zero) (.var 0) (fun |0=>b |_=>m) (by decide)
  have e1 : D T Δ (.eq (Term.var q *ₜ m +ₜ v) (v +ₜ m *ₜ Term.var q)) :=
    Polynomial.ring (.var 0 *ₜ .var 1 +ₜ .var 2) (.var 2 +ₜ .var 1 *ₜ .var 0)
      (fun |0=>.var q |1=>m |_=>v) (by decide)
  let p : Congruence T Δ m b v:=⟨.zero,.var q,eqTrans (eqTrans e0 e) e1⟩
  exact branch q hq fq (p.changeMod (eqSymm (betaModEq c i))) (mp (ltRwRight v (eqSymm (betaModEq c i))) lt)

theorem betaRewrite {b c i v w : Term} (hv : 11∉v.vars) (hw : 11∉w.vars)
    (e : D T Γ (.eq v w)) (d : D T Γ (betaL2 b c i v)) : D T Γ (betaL2 b c i w) := by
  let x:=freshVar (11::(b.vars++c.vars++i.vars))
  have h := freshVar_not_mem (11::(b.vars++c.vars++i.vars))
  simp only [List.mem_cons,List.mem_append,not_or] at h
  have hx11 : x≠11:=h.1
  have hxb : x∉b.vars:=h.2.1.1
  have hxc : x∉c.vars:=h.2.1.2
  have hxi : x∉i.vars:=h.2.2
  let p:=betaL2 b c i (.var x)
  have sub (r : Term) : p.subst0 x r=betaL2 b c i r := by
    change (betaL2 b c i (.var x)).subst0 x r=betaL2 b c i r
    rw [betaL2,betaL2,← L2Logic.ofPA_subst0]
    simp [betaForm,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,
      PALogic.Spec.PA.Form.subst,Term.subst,term_subst_of_not_mem b x r hxb,
      term_subst_of_not_mem c x r hxc,term_subst_of_not_mem i x r hxi,Ne.symm hx11,Term.num]
  have safe (r : Term) (h : 11∉r.vars) : SafeSubst0 x r p := by
    change SafeSubst0 x r (betaL2 b c i (.var x))
    rw [betaL2,L2Logic.ofPA_safeSubst0]
    simp [betaForm,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,
      PALogic.Spec.PA.SafeSubst,h]
  have eq : D T Γ (.imp (.eq v w) (.imp (p.subst0 x v) (p.subst0 x w))) :=
    lift (.ax (.eqSubst x v w p (safe v hv) (safe w hw)))
  rw [sub,sub] at eq
  exact mp (mp eq e) d

theorem betaFromCong {b c i v : Term} (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉i.vars)
    (hv : 11∉v.vars) (freshΓ : ∀ f∈Γ,11∉f.freeNumVars)
    (p : Congruence T Γ (betaMod c i) b v) (lt : D T Γ (.lt v (betaMod c i))) :
    D T Γ (betaL2 b c i v) := by
  let goal:=betaL2 b c i v
  let avoid:=Γ.flatMap L2.Form.freeNumVars ++ goal.freeNumVars
  obtain ⟨r,hr11,_,_,_,hra,d⟩:=betaTotalityAvoid (T:=T) b c i avoid hb hc hi
  have ex : D T Γ (.ex0 r (betaL2 b c i (.var r))) := lift d
  apply ex0Elim ex
  · let B:=betaL2 b c i (.var r)
    let Δ:=Γ++[B]
    have bProof : D T Δ B:=hyp (by simp [Δ])
    have freshΔ : ∀ f∈Δ,11∉f.freeNumVars := by
      intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact freshΓ _ h
      · have e : f=B:=by simpa using h
        subst f
        exact betaFresh11 _ _ _ _ hb hc hi (by simp [Term.vars,Ne.symm hr11])
    apply withBetaCong hb hc hi (by simp [Term.vars,Ne.symm hr11]) freshΔ bProof
    intro q _ _ w hlt
    let Φ:=Δ++[divBody b (.succ (betaProduct c i)) (.var q) (.var r)]
    have pc := p.weaken (Δ:=Φ) (by
      intro f hf; exact List.mem_append_left _ (List.mem_append_left _ hf))
    have hltv : D T Φ (.lt v (betaMod c i)):=weaken lt (by
      intro f hf; exact List.mem_append_left _ (List.mem_append_left _ hf))
    have hltv' := mp (ltRwRight v (betaModEq c i)) hltv
    have hltr' := mp (ltRwRight (.var r) (betaModEq c i)) hlt
    have eq := ((w.symm.trans pc).changeMod (betaModEq c i)).sameSmall hltr' hltv'
    exact betaRewrite (by simp [Term.vars,Ne.symm hr11]) hv eq (weaken bProof (fun f hf=>List.mem_append_left _ hf))
  · intro f hf hm
    exact hra (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f,hf,hm⟩))
  · intro hm; exact hra (List.mem_append_right _ hm)

#print axioms withBetaCong
#print axioms betaRewrite
#print axioms betaFromCong
end L2Logic.ACA0.Context
