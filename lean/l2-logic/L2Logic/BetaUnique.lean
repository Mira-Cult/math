import L2Logic.BetaTotality
import L2Logic.ArithmeticRemainderUnique

/-! Actual source functionality of the exact Gödel beta predicate in
the original PA graph syntax. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def betaL2 (b c i v : Term) : L2.Form := L2Logic.L2.ofPA (betaForm b c i v)
def betaProduct (c i : Term) : Term := .mul (.add i (.num 1)) c

theorem betaFresh11 (b c i v : Term) (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉i.vars) (hv : 11∉v.vars) :
    11∉(betaL2 b c i v).freeNumVars := by
  intro h
  rw [betaL2,L2Logic.ofPA_freeNumVars] at h
  exact (freeVars_betaForm_subset h).elim hb (fun h=>h.elim hc (fun h=>h.elim hi hv))

theorem withBetaDiv {b c i v : Term} {goal : L2.Form}
    (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉i.vars) (hv : 11∉v.vars)
    (freshΓ : ∀ f∈Γ,11∉f.freeNumVars)
    (d : D T Γ (betaL2 b c i v))
    (branch : ∀ q : Nat, q≠11 → 11∉(divBody b (.succ (betaProduct c i)) (.var q) v).freeNumVars →
      D T (Γ++[divBody b (.succ (betaProduct c i)) (.var q) v]) goal) : D T Γ goal := by
  let vars:=11::(b.vars++c.vars++i.vars++v.vars++Γ.flatMap L2.Form.freeNumVars++goal.freeNumVars)
  let q:=freshVar vars
  have fq : q∉vars := freshVar_not_mem vars
  have hq11 : q≠11:=by intro h; exact fq (by simp [vars,h])
  have hqb : q∉b.vars:=by intro h; exact fq (by simp [vars,h])
  have hqc : q∉c.vars:=by intro h; exact fq (by simp [vars,h])
  have hqi : q∉i.vars:=by intro h; exact fq (by simp [vars,h])
  have hqv : q∉v.vars:=by intro h; exact fq (by simp [vars,h])
  let s:=betaProduct c i
  let m:=Term.add (.num 1) s
  have hqs : q∉s.vars := by simp [s,betaProduct,Term.vars,Term.num,hqc,hqi]
  have hs11 : 11∉s.vars:=by simp [s,betaProduct,Term.vars,Term.num,hc,hi]
  let E:=L2.Form.and (.lt (.var 11) (.succ b)) (.eq b (.add (.mul (.var 11) m) v))
  let Dv := divBody b (.succ s) (.var q) v
  let H:=under T Γ
  have d' : D T Γ (.and (.lt v m) (.ex0 11 E)):=d
  have lt : D T Γ (.lt v m):=H.mp (H.and_left _ _) d'
  have ex : D T Γ (.ex0 11 E):=H.mp (H.and_right _ _) d'
  have obtainQ : D T Γ (.ex0 q Dv) := by
    apply ex0Elim ex
    · let Δ:=Γ++[E]
      let H':=under T Δ
      have e : D T Δ E:=hyp (by simp [Δ])
      have eq : D T Δ (.eq b (.add (.mul (.var 11) m) v)):=H'.mp (H'.and_right _ _) e
      have lt' : D T Δ (.lt v m) := weaken lt (fun f hf=>List.mem_append_left _ hf)
      have modE : D T Δ (.eq m (.succ s)) :=
        eqTrans (liftPA (succ_add .zero s)) (congrSucc (liftPA (zero_add s)))
      have eq' := eqTrans eq (congrAddLeft v (congrMulRight (.var 11) modE))
      have lt'' := mp (ltRwRight v modE) lt'
      have b' : D T Δ (divBody b (.succ s) (.var 11) v) := H'.and_intro eq' lt''
      have eqSub : Dv.subst0 q (.var 11)=divBody b (.succ s) (.var 11) v := by
        simp [Dv,divBody,L2.Form.and,L2.Form.subst0,Term.subst,term_subst_of_not_mem b q _ hqb,
          term_subst_of_not_mem s q _ hqs,term_subst_of_not_mem v q _ hqv]
      apply ex0Intro (s:=.var 11)
      · simp [Dv,divBody,L2.Form.and,SafeSubst0]
      · rwa [eqSub]
    · exact freshΓ
    · simp [Dv,divBody,L2.Form.ex0,L2.Form.and,L2.Form.freeNumVars,Term.vars,hb,hv,hs11,Ne.symm hq11]
  have freshD : 11∉Dv.freeNumVars := by
    simp [Dv,divBody,L2.Form.and,L2.Form.freeNumVars,Term.vars,hb,hv,hs11,Ne.symm hq11]
  apply ex0Elim obtainQ (branch q hq11 freshD)
  · intro f hf hmem
    exact fq (by
      have h : q∈Γ.flatMap L2.Form.freeNumVars:=List.mem_flatMap.mpr ⟨f,hf,hmem⟩
      simp [vars,h])
  · intro h; exact fq (by simp [vars,h])

theorem betaUnique (b c i v w : Term) (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉i.vars)
    (hv : 11∉v.vars) (hw : 11∉w.vars) :
    L2Logic.ACA0.Derives T (.imp (betaL2 b c i v) (.imp (betaL2 b c i w) (.eq v w))) := by
  change D T [] (.imp (betaL2 b c i v) (.imp (betaL2 b c i w) (.eq v w)))
  apply introImp
  apply introImp
  let Γ:=[betaL2 b c i v,betaL2 b c i w]
  have d₁ : D T Γ (betaL2 b c i v):=hyp (by simp [Γ])
  have d₂ : D T Γ (betaL2 b c i w):=hyp (by simp [Γ])
  have freshΓ : ∀ f∈Γ,11∉f.freeNumVars := by
    intro f hf
    simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact betaFresh11 _ _ _ _ hb hc hi hv
    · exact betaFresh11 _ _ _ _ hb hc hi hw
  apply withBetaDiv hb hc hi hv freshΓ d₁
  intro q₁ _ hq₁
  let B₁:=divBody b (.succ (betaProduct c i)) (.var q₁) v
  let Δ:=Γ++[B₁]
  have d₂' : D T Δ (betaL2 b c i w):=weaken d₂ (fun f hf=>List.mem_append_left _ hf)
  have freshΔ : ∀ f∈Δ,11∉f.freeNumVars := by
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact freshΓ f h
    · have e : f=B₁:=by simpa using h
      subst f; exact hq₁
  apply withBetaDiv hb hc hi hw freshΔ d₂'
  intro q₂ _ _
  let B₂:=divBody b (.succ (betaProduct c i)) (.var q₂) w
  let H:=under T (Δ++[B₂])
  have h₁ : D T (Δ++[B₂]) B₁:=hyp (by simp [Δ])
  have h₂ : D T (Δ++[B₂]) B₂:=hyp (by simp)
  exact H.mp (H.and_right _ _) (divisionUnique h₁ h₂)

#print axioms withBetaDiv
#print axioms betaUnique
end L2Logic.ACA0.Context
