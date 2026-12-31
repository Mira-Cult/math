import L2Logic.PRGraphMultiSubst

/-! Literal bounded agreement invariant for two beta-coded recursive
traces. Every value comparison is an object-arithmetic formula. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

structure AgreementData where
  b : Term
  c : Term
  b' : Term
  c' : Term
  k : Term
  r : Nat
  s : Nat

namespace AgreementData
def clause (A : AgreementData) (i : Term) : L2.Form :=
  .all0 A.r (.all0 A.s (.imp (betaL2 A.b A.c i (.var A.r))
    (.imp (betaL2 A.b' A.c' i (.var A.s)) (.eq (.var A.r) (.var A.s)))))
def invariant (A : AgreementData) (i : Term) : L2.Form :=
  .imp (.lt i (.succ A.k)) (A.clause i)

def params (A : AgreementData) := A.b.vars++A.c.vars++A.b'.vars++A.c'.vars++A.k.vars
def Ready (A : AgreementData) :=
  A.r≠A.s ∧ A.r≠11 ∧ A.s≠11 ∧ A.r∉A.params ∧ A.s∉A.params

theorem paramFresh {A : AgreementData} {x : Nat} (h : x∉A.params) :
    x∉A.b.vars ∧ x∉A.c.vars ∧ x∉A.b'.vars ∧ x∉A.c'.vars ∧ x∉A.k.vars := by
  simpa [params,List.mem_append] using h

theorem arith (A : AgreementData) (i : Term) : IsArith (A.invariant i) := by
  simp [invariant,clause,IsArith,betaL2,PALogic.Spec.TraceEncoding.betaForm,
    PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,ofPA]

theorem introAgreement {A : AgreementData} (ready : A.Ready) {i : Term}
    (ri : A.r∉i.vars) (si : A.s∉i.vars)
    (fr : ∀ p∈Γ,A.r∉p.freeNumVars) (fs : ∀ p∈Γ,A.s∉p.freeNumVars)
    (branch : D T (Γ++[.lt i (.succ A.k)]++
      [betaL2 A.b A.c i (.var A.r)]++[betaL2 A.b' A.c' i (.var A.s)])
      (.eq (.var A.r) (.var A.s))) : D T Γ (A.invariant i) := by
  apply introImp
  apply gen0
  · apply gen0
    · exact introImp (introImp branch)
    · intro p hp
      rcases List.mem_append.mp hp with h|h
      · exact fs p h
      · have e : p=.lt i (.succ A.k):=by simpa using h
        subst p
        simp [L2.Form.freeNumVars,Term.vars,si,(paramFresh ready.2.2.2.2).2.2.2.2]
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact fr p h
    · have e : p=.lt i (.succ A.k):=by simpa using h
      subst p
      simp [L2.Form.freeNumVars,Term.vars,ri,(paramFresh ready.2.2.2.1).2.2.2.2]

theorem atIndex {A : AgreementData} (ready : A.Ready) {i u v : Term}
    (ri : A.r∉i.vars) (si : A.s∉i.vars)
    (u11 : 11∉u.vars) (v11 : 11∉v.vars) (su : A.s∉u.vars)
    (agree : D T Γ (A.invariant i)) (lt : D T Γ (.lt i (.succ A.k)))
    (d : D T Γ (betaL2 A.b A.c i u)) (e : D T Γ (betaL2 A.b' A.c' i v)) :
    D T Γ (.eq u v) := by
  have h := mp agree lt
  have all := all0Elim h u (by simp [SafeSubst0,su,betaSafe _ _ _ _ _ _ u11])
  obtain ⟨rb,rc,rb',rc',rk⟩:=paramFresh ready.2.2.2.1
  obtain ⟨sb,sc,sb',sc',sk⟩:=paramFresh ready.2.2.2.2
  have subR : (L2.Form.all0 A.s (.imp (betaL2 A.b A.c i (.var A.r))
      (.imp (betaL2 A.b' A.c' i (.var A.s)) (.eq (.var A.r) (.var A.s))))).subst0 A.r u =
      .all0 A.s (.imp (betaL2 A.b A.c i u) (.imp (betaL2 A.b' A.c' i (.var A.s)) (.eq u (.var A.s)))) := by
    simp [L2.Form.subst0,Term.subst,Ne.symm ready.1,betaSubst _ _ _ _ _ _ ready.2.1,
      term_subst_of_not_mem A.b _ _ rb,term_subst_of_not_mem A.c _ _ rc,
      term_subst_of_not_mem A.b' _ _ rb',term_subst_of_not_mem A.c' _ _ rc',
      term_subst_of_not_mem i _ _ ri]
  rw [subR] at all
  have all' := all0Elim all v (by simp [SafeSubst0,betaSafe _ _ _ _ _ _ v11])
  have subS : (L2.Form.imp (betaL2 A.b A.c i u)
      (.imp (betaL2 A.b' A.c' i (.var A.s)) (.eq u (.var A.s)))).subst0 A.s v =
      .imp (betaL2 A.b A.c i u) (.imp (betaL2 A.b' A.c' i v) (.eq u v)) := by
    simp [L2.Form.subst0,Term.subst,betaSubst _ _ _ _ _ _ ready.2.2.1,
      term_subst_of_not_mem A.b _ _ sb,term_subst_of_not_mem A.c _ _ sc,
      term_subst_of_not_mem A.b' _ _ sb',term_subst_of_not_mem A.c' _ _ sc',
      term_subst_of_not_mem i _ _ si,term_subst_of_not_mem u _ _ su]
  rw [subS] at all'
  exact mp (mp all' d) e

theorem stageSub {A : AgreementData} {x : Nat} (fresh : x∉11::A.r::A.s::A.params) (t : Term) :
    (A.invariant (.var x)).subst0 x t=A.invariant t := by
  have x11 : x≠11:=fun e=>fresh (by simp [e])
  have xr : A.r≠x:=fun e=>fresh (by simp [e])
  have xs : A.s≠x:=fun e=>fresh (by simp [e])
  have h : x∉A.params:=fun e=>fresh (by simp [e])
  obtain ⟨hb,hc,hb',hc',hk⟩:=paramFresh h
  simp [invariant,clause,L2.Form.subst0,Term.subst,xr,xs,betaSubst _ _ _ _ _ _ x11,
    term_subst_of_not_mem A.b _ _ hb,term_subst_of_not_mem A.c _ _ hc,
    term_subst_of_not_mem A.b' _ _ hb',term_subst_of_not_mem A.c' _ _ hc',
    term_subst_of_not_mem A.k _ _ hk]

theorem invariantFreeRS (A : AgreementData) (ready : A.Ready) (i : Term)
    (ri : A.r∉i.vars) (si : A.s∉i.vars) :
    A.r∉(A.invariant i).freeNumVars ∧ A.s∉(A.invariant i).freeNumVars := by
  have rk:=(paramFresh ready.2.2.2.1).2.2.2.2
  have sk:=(paramFresh ready.2.2.2.2).2.2.2.2
  simp [invariant,clause,L2.Form.freeNumVars,Term.vars,ri,si,rk,sk]

theorem stageSafe (A : AgreementData) {x : Nat} {i t : Term}
    (r : A.r∉t.vars) (s : A.s∉t.vars) (h11 : 11∉t.vars) :
    SafeSubst0 x t (A.invariant i) := by
  simp [invariant,clause,SafeSubst0,r,s,betaSafe _ _ _ _ _ _ h11]

end AgreementData

theorem betaValueEq {b c i u v : Term}
    (hb : 11∉b.vars) (hc : 11∉c.vars) (hi : 11∉i.vars) (hu : 11∉u.vars) (hv : 11∉v.vars)
    (d : D T Γ (betaL2 b c i u)) (e : D T Γ (betaL2 b c i v)) : D T Γ (.eq u v) :=
  mp (mp (lift (betaUnique b c i u v hb hc hi hu hv)) d) e

#print axioms AgreementData.introAgreement
#print axioms AgreementData.atIndex
end L2Logic.ACA0.Context
