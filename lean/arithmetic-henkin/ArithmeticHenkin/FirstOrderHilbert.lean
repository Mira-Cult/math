import L2Logic.ACA0Context
import L2Logic.ArithmeticContext

/-! First-order source proof calculus with two fixed unary predicates.
The presentation shares the original L2 formula and numerical axiom
constructors; no set generalization, set-quantifier rule or comprehension
is admitted. Logical schemata are allowed on all formulas for convenience;
the arithmetical erasure below eliminates opaque set-quantified atoms. -/
set_option autoImplicit false
namespace L2Logic.ACA0.FirstOrder
open L2Logic.L2
open PALogic.Spec.PA (Term)
open LogicCommon.Hilbert

inductive Axiom : Form→Prop where
  | k1 (p q:Form):Axiom (.imp p (.imp q p))
  | k2 (p q r:Form):Axiom (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | k3 (p q:Form):Axiom (.imp (.imp (.neg q) (.neg p)) (.imp p q))
  | all0Dist (x:Nat)(p q:Form):Axiom (.imp (.all0 x (.imp p q)) (.imp (.all0 x p) (.all0 x q)))
  | all0Vacuous (x:Nat)(p:Form)(h:x∉p.freeNumVars):Axiom (.imp p (.all0 x p))
  | all0Elim (x:Nat)(t:Term)(p:Form)(h:SafeSubst0 x t p):Axiom (.imp (.all0 x p) (p.subst0 x t))
  /-- A derived alpha conversion. In the original scoped checker it
  becomes an identity sequent after capture-safe name translation. -/
  | rename0 (x y:Nat)(p:Form)(xy:x≠y)(fresh:y∉p.freeNumVars)(safe:SafeSubst0 x (.var y) p):
      Axiom (.imp (.all0 y (p.subst0 x (.var y))) (.all0 x p))
  | eqRefl (t:Term):Axiom (.eq t t)
  | eqSubst (x:Nat)(t u:Term)(p:Form)(ht:SafeSubst0 x t p)(hu:SafeSubst0 x u p):
      Axiom (.imp (.eq t u) (.imp (p.subst0 x t) (p.subst0 x u)))
  | pa1 (t:Term):Axiom (.neg (.eq (.succ t) .zero))
  | pa2 (t u:Term):Axiom (.imp (.eq (.succ t) (.succ u)) (.eq t u))
  | pa3 (t:Term):Axiom (.eq (.add t .zero) t)
  | pa4 (t u:Term):Axiom (.eq (.add t (.succ u)) (.succ (.add t u)))
  | pa5 (t:Term):Axiom (.eq (.mul t .zero) .zero)
  | pa6 (t u:Term):Axiom (.eq (.mul t (.succ u)) (.add (.mul t u) t))
  | ltZero (t:Term):Axiom (.neg (.lt t .zero))
  | ltSucc (t u:Term):Axiom (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u)))
  | ind (x:Nat)(p:Form)(ha:IsArith p)(h0:SafeSubst0 x .zero p)(hs:SafeSubst0 x (.succ (.var x)) p):
      Axiom (inductionAx x p)

inductive Derives (T : Form→Prop) : Form→Prop where
  | ax {p}:Axiom p→Derives T p
  | extra {p}:T p→Derives T p
  | mp {p q}:Derives T (.imp p q)→Derives T p→Derives T q
  | gen0 (x:Nat){p}:Derives T p→Derives T (.all0 x p)

def hilbert (T : Form→Prop) : LogicCommon.Hilbert Form where
  derives:=Derives T
  imp:=Form.imp
  neg:=Form.neg
  mp:=Derives.mp
  k1 p q:=.ax (.k1 p q)
  k2 p q r:=.ax (.k2 p q r)
  k3 p q:=.ax (.k3 p q)
abbrev close (T : Form→Prop):=LogicCommon.Hilbert.Context.close (hilbert T)
abbrev D (T : Form→Prop):=LogicCommon.Hilbert.Context.D (hilbert T)
abbrev under (T : Form→Prop):=LogicCommon.Hilbert.Context.under (hilbert T)
def numQuant (T : Form→Prop):LogicCommon.Hilbert.Context.Quantifier Nat (hilbert T) where
  all:=Form.all0
  fresh x p:=x∉p.freeNumVars
  gen:=Derives.gen0
  dist x p q:=.ax (.all0Dist x p q)
  vacuous x p h:=.ax (.all0Vacuous x p h)
variable {T : Form→Prop} {Γ Δ : List Form}
theorem hyp {p:Form}(h:p∈Γ):D T Γ p:=LogicCommon.Hilbert.Context.hyp (hilbert T) h
theorem lift {p:Form}(h:Derives T p):D T Γ p:=LogicCommon.Hilbert.Context.lift (hilbert T) Γ h
theorem mp {p q:Form}(d:D T Γ (.imp p q))(h:D T Γ p):D T Γ q:=LogicCommon.Hilbert.Context.mp (hilbert T) d h
theorem weaken {p:Form}(d:D T Γ p)(inc:∀ q∈Γ,q∈Δ):D T Δ p:=LogicCommon.Hilbert.Context.weaken (hilbert T) d inc
theorem introImp {p q:Form}(d:D T (Γ++[p]) q):D T Γ (.imp p q):=LogicCommon.Hilbert.Context.introImp (hilbert T) d
theorem gen0 {x:Nat}{p:Form}(d:D T Γ p)(fresh:∀ f∈Γ,x∉f.freeNumVars):D T Γ (.all0 x p):=
  LogicCommon.Hilbert.Context.gen (hilbert T) (numQuant T) d fresh
theorem all0Elim {x:Nat}{p:Form}(d:D T Γ (.all0 x p))(s:Term)(safe:SafeSubst0 x s p):D T Γ (p.subst0 x s):=
  mp (lift (.ax (.all0Elim x s p safe))) d
theorem all0Self {x:Nat}{p:Form}(d:D T Γ (.all0 x p)):D T Γ p:=by
  simpa only [L2Logic.ACA0.Context.substNumSelf] using all0Elim d (.var x) (L2Logic.ACA0.Context.safeNumSelf x p)
theorem eqRefl (t:Term):D T Γ (.eq t t):=lift (.ax (.eqRefl t))
theorem eqSubst {x:Nat}{p:Form}{t u:Term}(ht:SafeSubst0 x t p)(hu:SafeSubst0 x u p)
    (e:D T Γ (.eq t u))(h:D T Γ (p.subst0 x t)):D T Γ (p.subst0 x u):=
  mp (mp (lift (.ax (.eqSubst x t u p ht hu))) e) h

def erase : Form→Form
  | .eq t s=>.eq t s
  | .lt t s=>.lt t s
  | .mem t X=>.mem t X
  | .imp p q=>.imp (erase p) (erase q)
  | .neg p=>.neg (erase p)
  | .all0 x p=>.all0 x (erase p)
  | .all1 _ _=>.bot

theorem eraseArith (p:Form):IsArith (erase p):=by
  induction p with
  | eq | lt | mem | all1=>trivial
  | imp p q ih jh=>exact ⟨ih,jh⟩
  | neg p ih | all0 _ p ih=>exact ih
theorem eraseId (p:Form)(h:IsArith p):erase p=p:=by
  induction p with
  | eq | lt | mem=>rfl
  | all1=>contradiction
  | imp p q ih jh=>simp [erase,ih h.1,jh h.2]
  | neg p ih | all0 _ p ih=>simp [erase,ih h]
theorem eraseVars (p:Form):∀ x∈(erase p).freeNumVars,x∈p.freeNumVars:=by
  induction p with
  | eq | lt | mem=>exact fun _ h=>h
  | all1=>simp [erase,Form.bot,Form.freeNumVars,Term.vars]
  | imp p q ih jh=>simp only [erase,Form.freeNumVars,List.mem_append];exact fun x h=>h.elim (fun hp=>.inl (ih x hp)) (fun hq=>.inr (jh x hq))
  | neg p ih=>exact ih
  | all0 y p ih=>
    simp only [erase,Form.freeNumVars,List.mem_filter]
    exact fun x h=>⟨ih x h.1,h.2⟩
theorem eraseSafe (p:Form)(x:Nat)(t:Term)(h:SafeSubst0 x t p):SafeSubst0 x t (erase p):=by
  induction p with
  | eq | lt | mem | all1=>trivial
  | imp p q ih jh=>exact ⟨ih h.1,jh h.2⟩
  | neg p ih=>exact ih h
  | all0 y p ih=>exact h.elim Or.inl (fun h=>.inr ⟨h.1,ih h.2⟩)
theorem eraseSubst (p:Form)(x:Nat)(t:Term):erase (p.subst0 x t)=(erase p).subst0 x t:=by
  induction p with
  | eq | lt | mem | all1=>rfl
  | imp p q ih jh=>simp [Form.subst0,erase,ih,jh]
  | neg p ih=>simp [Form.subst0,erase,ih]
  | all0 y p ih=>by_cases h:y=x <;> simp [Form.subst0,erase,h,ih]

#print axioms eraseArith
#print axioms eraseSubst
end L2Logic.ACA0.FirstOrder
