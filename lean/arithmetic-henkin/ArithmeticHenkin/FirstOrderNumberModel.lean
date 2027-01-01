import ArithmeticHenkin.FirstOrderSaturation
import ArithmeticHenkin.PAInductionExpansion

/-! Numerical term quotient of the saturated *first-order* source
diagram. Atomic predicates and arithmetic operations respect literal
equality-substitution theorems of that calculus. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace L2Logic.ACA0.FirstOrder
open L2Logic.L2 PALogic.PAControls
open PALogic.Spec.PA (Term)
open LogicCommon.Hilbert
open L2Logic.ACA0.DefinableSets
noncomputable section
variable {T : Form→Prop} (s : Seed T)

theorem Seed.hasAx {p:Form}(h:Axiom p):s.Has p:=s.hasProof (lift (.ax h))
theorem Seed.hasEqSub {p:Form}{x:Nat}{t u:Term}
    (ht:SafeSubst0 x t p)(hu:SafeSubst0 x u p)
    (e:s.Has (.eq t u))(h:s.Has (p.subst0 x t)):s.Has (p.subst0 x u):=
  s.hasMp (s.hasMp (s.hasAx (.eqSubst x t u p ht hu)) e) h

theorem Seed.hasOr (p q:Form):s.Has (.or p q)↔s.Has p∨s.Has q:=by
  change s.Has (.imp (.neg p) q)↔_
  rw [s.hasImp,s.hasNeg]
  classical
  exact ⟨fun h=>if hp:s.Has p then .inl hp else .inr (h hp),fun h np=>h.elim (fun hp=>False.elim (np hp)) id⟩

def numberRel (a b:Term):Prop:=s.Has (.eq a b)
theorem numberRefl (a:Term):numberRel s a a:=s.hasAx (.eqRefl a)
theorem numberSymm {a b:Term}(h:numberRel s a b):numberRel s b a:=by
  let x:=freshVar a.vars
  have hx:x∉a.vars:=freshVar_not_mem _
  let p:=Form.eq (.var x) a
  have ea:p.subst0 x a=.eq a a:=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ hx]
  have eb:p.subst0 x b=.eq b a:=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ hx]
  have q:s.Has (p.subst0 x a):=ea ▸ numberRefl s a
  unfold numberRel
  rw [←eb]
  exact s.hasEqSub (x:=x) (p:=p) (by trivial) (by trivial) h q

theorem numberTrans {a b c:Term}(h:numberRel s a b)(k:numberRel s b c):numberRel s a c:=by
  let x:=freshVar a.vars
  have hx:x∉a.vars:=freshVar_not_mem _
  let p:=Form.eq a (.var x)
  have eb:p.subst0 x b=.eq a b:=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ hx]
  have ec:p.subst0 x c=.eq a c:=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ hx]
  have q:s.Has (p.subst0 x b):=eb ▸ h
  unfold numberRel
  rw [←ec]
  exact s.hasEqSub (x:=x) (p:=p) (by trivial) (by trivial) k q

def numberSetoid : Setoid Term where
  r:=numberRel s
  iseqv:=⟨numberRefl s,numberSymm s,numberTrans s⟩
abbrev Number:=Quotient (numberSetoid s)
def mkNumber (t:Term):Number s:=Quotient.mk _ t
def representative (m:Number s):Term:=Classical.choose (Quotient.exists_rep m)
theorem representativeExact (m:Number s):mkNumber s (representative s m)=m:=
  Classical.choose_spec (Quotient.exists_rep m)
theorem numberEqual (a b:Term):mkNumber s a=mkNumber s b↔s.Has (.eq a b):=
  ⟨Quotient.exact,fun h=>@Quotient.sound _ (numberSetoid s) a b h⟩

/-- Congruence for arbitrary literal atomic formula with a single hole. -/
theorem atomicCong {p:Form}{x:Nat}{a b:Term} (h:numberRel s a b)
    (ha:SafeSubst0 x a p)(hb:SafeSubst0 x b p):
    s.Has (p.subst0 x a)↔s.Has (p.subst0 x b):=
  ⟨s.hasEqSub ha hb h,s.hasEqSub hb ha (numberSymm s h)⟩

theorem succCong {a b:Term}(h:numberRel s a b):numberRel s (.succ a) (.succ b):=by
  let x:=freshVar a.vars
  have hx:x∉a.vars:=freshVar_not_mem _
  let p:=Form.eq (.succ a) (.succ (.var x))
  have ea:p.subst0 x a=.eq (.succ a) (.succ a):=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ hx]
  have eb:p.subst0 x b=.eq (.succ a) (.succ b):=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ hx]
  have q:s.Has (p.subst0 x a):=ea ▸ numberRefl s (.succ a)
  unfold numberRel
  rw [←eb]
  exact (atomicCong s h (p:=p) (x:=x) (by trivial) (by trivial)).mp q

theorem addCongLeft {a b:Term}(c:Term)(h:numberRel s a b):numberRel s (.add a c) (.add b c):=by
  let x:=freshVar (a.vars++c.vars)
  have ha:x∉a.vars:=fun h=>freshVar_not_mem _ (List.mem_append_left _ h)
  have hc:x∉c.vars:=fun h=>freshVar_not_mem _ (List.mem_append_right _ h)
  let p:=Form.eq (.add a c) (.add (.var x) c)
  have ea:p.subst0 x a=.eq (.add a c) (.add a c):=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ ha,term_subst_of_not_mem _ _ _ hc]
  have eb:p.subst0 x b=.eq (.add a c) (.add b c):=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ ha,term_subst_of_not_mem _ _ _ hc]
  have q:s.Has (p.subst0 x a):=ea ▸ numberRefl s (.add a c)
  unfold numberRel
  rw [←eb];exact (atomicCong s h (p:=p) (x:=x) (by trivial) (by trivial)).mp q

theorem addCongRight {a b:Term}(c:Term)(h:numberRel s a b):numberRel s (.add c a) (.add c b):=by
  let x:=freshVar (a.vars++c.vars)
  have ha:x∉a.vars:=fun h=>freshVar_not_mem _ (List.mem_append_left _ h)
  have hc:x∉c.vars:=fun h=>freshVar_not_mem _ (List.mem_append_right _ h)
  let p:=Form.eq (.add c a) (.add c (.var x))
  have ea:p.subst0 x a=.eq (.add c a) (.add c a):=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ ha,term_subst_of_not_mem _ _ _ hc]
  have eb:p.subst0 x b=.eq (.add c a) (.add c b):=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ ha,term_subst_of_not_mem _ _ _ hc]
  have q:s.Has (p.subst0 x a):=ea ▸ numberRefl s (.add c a)
  unfold numberRel
  rw [←eb];exact (atomicCong s h (p:=p) (x:=x) (by trivial) (by trivial)).mp q
theorem mulCongLeft {a b:Term}(c:Term)(h:numberRel s a b):numberRel s (.mul a c) (.mul b c):=by
  let x:=freshVar (a.vars++c.vars)
  have ha:x∉a.vars:=fun h=>freshVar_not_mem _ (List.mem_append_left _ h)
  have hc:x∉c.vars:=fun h=>freshVar_not_mem _ (List.mem_append_right _ h)
  let p:=Form.eq (.mul a c) (.mul (.var x) c)
  have ea:p.subst0 x a=.eq (.mul a c) (.mul a c):=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ ha,term_subst_of_not_mem _ _ _ hc]
  have eb:p.subst0 x b=.eq (.mul a c) (.mul b c):=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ ha,term_subst_of_not_mem _ _ _ hc]
  have q:s.Has (p.subst0 x a):=ea ▸ numberRefl s (.mul a c)
  unfold numberRel
  rw [←eb];exact (atomicCong s h (p:=p) (x:=x) (by trivial) (by trivial)).mp q

theorem mulCongRight {a b:Term}(c:Term)(h:numberRel s a b):numberRel s (.mul c a) (.mul c b):=by
  let x:=freshVar (a.vars++c.vars)
  have ha:x∉a.vars:=fun h=>freshVar_not_mem _ (List.mem_append_left _ h)
  have hc:x∉c.vars:=fun h=>freshVar_not_mem _ (List.mem_append_right _ h)
  let p:=Form.eq (.mul c a) (.mul c (.var x))
  have ea:p.subst0 x a=.eq (.mul c a) (.mul c a):=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ ha,term_subst_of_not_mem _ _ _ hc]
  have eb:p.subst0 x b=.eq (.mul c a) (.mul c b):=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ ha,term_subst_of_not_mem _ _ _ hc]
  have q:s.Has (p.subst0 x a):=ea ▸ numberRefl s (.mul c a)
  unfold numberRel
  rw [←eb];exact (atomicCong s h (p:=p) (x:=x) (by trivial) (by trivial)).mp q

theorem lessCongLeft {a b:Term}(c:Term)(h:numberRel s a b):s.Has (.lt a c)↔s.Has (.lt b c):=by
  let x:=freshVar c.vars
  have hc:x∉c.vars:=freshVar_not_mem _
  let p:=Form.lt (.var x) c
  have ea:p.subst0 x a=.lt a c:=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ hc]
  have eb:p.subst0 x b=.lt b c:=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ hc]
  rw [←ea,←eb];exact atomicCong s (p:=p) (x:=x) h (by trivial) (by trivial)
theorem lessCongRight {a b:Term}(c:Term)(h:numberRel s a b):s.Has (.lt c a)↔s.Has (.lt c b):=by
  let x:=freshVar c.vars
  have hc:x∉c.vars:=freshVar_not_mem _
  let p:=Form.lt c (.var x)
  have ea:p.subst0 x a=.lt c a:=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ hc]
  have eb:p.subst0 x b=.lt c b:=by simp [p,Form.subst0,Term.subst,term_subst_of_not_mem _ _ _ hc]
  rw [←ea,←eb];exact atomicCong s (p:=p) (x:=x) h (by trivial) (by trivial)
theorem memCong {a b:Term}(X:Nat)(h:numberRel s a b):s.Has (.mem a X)↔s.Has (.mem b X):=
  by simpa [Form.subst0,Term.subst] using atomicCong s (p:=.mem (.var 0) X) (x:=0) h (by trivial) (by trivial)

def arithmetic : Arithmetic (Number s) where
  zero:=mkNumber s .zero
  succ:=fun a=>Quotient.liftOn a (fun t=>mkNumber s (.succ t)) (fun _ _ h=>Quotient.sound (succCong s h))
  add:=fun a b=>Quotient.liftOn₂ a b (fun t u=>mkNumber s (.add t u))
    (fun _a b a' _b' h k=>Quotient.sound (numberTrans s (addCongLeft s b h) (addCongRight s a' k)))
  mul:=fun a b=>Quotient.liftOn₂ a b (fun t u=>mkNumber s (.mul t u))
    (fun _a b a' _b' h k=>Quotient.sound (numberTrans s (mulCongLeft s b h) (mulCongRight s a' k)))
  less:=fun a b=>Quotient.liftOn₂ a b (fun t u=>s.Has (.lt t u))
    (fun _a b a' _b' h k=>propext ((lessCongLeft s b h).trans (lessCongRight s a' k)))

def predicate (X:Nat):Number s→Prop:=fun a=>Quotient.liftOn a (fun t=>s.Has (.mem t X))
  (fun _ _ h=>propext (memCong s X h))

theorem zeroExact : (arithmetic s).zero=mkNumber s .zero:=rfl
theorem succExact (a:Term):(arithmetic s).succ (mkNumber s a)=mkNumber s (.succ a):=rfl
theorem addExact (a b:Term):(arithmetic s).add (mkNumber s a) (mkNumber s b)=mkNumber s (.add a b):=rfl
theorem mulExact (a b:Term):(arithmetic s).mul (mkNumber s a) (mkNumber s b)=mkNumber s (.mul a b):=rfl
theorem lessExact (a b:Term):(arithmetic s).less (mkNumber s a) (mkNumber s b)↔s.Has (.lt a b):=Iff.rfl
theorem predicateExact (X:Nat)(a:Term):predicate s X (mkNumber s a)↔s.Has (.mem a X):=Iff.rfl

#print axioms numberEqual
#print axioms arithmetic
#print axioms predicate
end
end L2Logic.ACA0.FirstOrder
