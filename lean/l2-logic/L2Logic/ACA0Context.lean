import L2Logic.ACA0Theory
import LogicCommon.HilbertContext

/-! Contextual first- and second-order rules in the original ACA0
Hilbert calculus. Every derived sequent is a literal implication
derivation in that calculus and retains its arithmetic-induction guard. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA
open LogicCommon.Hilbert

def hilbert (T : L2.Form→Prop) : LogicCommon.Hilbert L2.Form where
  derives := Derives T
  imp := L2.Form.imp
  neg := L2.Form.neg
  mp := Derives.mp
  k1 p q := .ax (.k1 p q)
  k2 p q r := .ax (.k2 p q r)
  k3 p q := .ax (.k3 p q)

abbrev close (T : L2.Form→Prop) := LogicCommon.Hilbert.Context.close (hilbert T)
abbrev D (T : L2.Form→Prop) := LogicCommon.Hilbert.Context.D (hilbert T)
abbrev under (T : L2.Form→Prop) := LogicCommon.Hilbert.Context.under (hilbert T)

def numQuant (T : L2.Form→Prop) : LogicCommon.Hilbert.Context.Quantifier Nat (hilbert T) where
  all := L2.Form.all0
  fresh x p := x∉p.freeNumVars
  gen := Derives.gen0
  dist x p q := .ax (.all0Dist x p q)
  vacuous x p h := .ax (.all0Vacuous x p h)

def setQuant (T : L2.Form→Prop) : LogicCommon.Hilbert.Context.Quantifier Nat (hilbert T) where
  all := L2.Form.all1
  fresh X p := X∉p.freeSetVars
  gen := Derives.gen1
  dist X p q := .ax (.all1Dist X p q)
  vacuous X p h := .ax (.all1Vacuous X p h)

variable {T : L2.Form→Prop} {Γ Δ : List L2.Form}
theorem hyp {p : L2.Form} (h : p∈Γ) : D T Γ p :=
  LogicCommon.Hilbert.Context.hyp (hilbert T) h
theorem lift {p : L2.Form} (h : Derives T p) : D T Γ p :=
  LogicCommon.Hilbert.Context.lift (hilbert T) Γ h
theorem mp {p q : L2.Form} (d : D T Γ (.imp p q)) (h : D T Γ p) : D T Γ q :=
  LogicCommon.Hilbert.Context.mp (hilbert T) d h
theorem weaken {p : L2.Form} (d : D T Γ p) (incl : ∀ q∈Γ,q∈Δ) : D T Δ p :=
  LogicCommon.Hilbert.Context.weaken (hilbert T) d incl
theorem introImp {p q : L2.Form} (d : D T (Γ++[p]) q) : D T Γ (.imp p q) :=
  LogicCommon.Hilbert.Context.introImp (hilbert T) d

theorem gen0 {x : Nat} {p : L2.Form} (d : D T Γ p) (fresh : ∀ f∈Γ,x∉f.freeNumVars) :
    D T Γ (.all0 x p) :=
  LogicCommon.Hilbert.Context.gen (hilbert T) (numQuant T) d fresh

theorem gen1 {X : Nat} {p : L2.Form} (d : D T Γ p) (fresh : ∀ f∈Γ,X∉f.freeSetVars) :
    D T Γ (.all1 X p) :=
  LogicCommon.Hilbert.Context.gen (hilbert T) (setQuant T) d fresh

theorem all0Elim {x : Nat} {p : L2.Form} (d : D T Γ (.all0 x p)) (s : Term) (safe : SafeSubst0 x s p) :
    D T Γ (p.subst0 x s) :=
  mp (lift (.ax (.all0Elim x s p safe))) d

theorem all1Elim {X : Nat} {p : L2.Form} (d : D T Γ (.all1 X p)) (Y : Nat) (safe : SafeSubst1 X Y p) :
    D T Γ (p.subst1 X Y) :=
  mp (lift (.ax (.all1Elim X Y p safe))) d

theorem safeNumSelf (x : Nat) (p : L2.Form) : SafeSubst0 x (.var x) p := by
  induction p <;> simp_all [SafeSubst0,Term.vars] <;> exact Decidable.em _

theorem safeSetSelf (X : Nat) (p : L2.Form) : SafeSubst1 X X p := by
  induction p <;> simp_all [SafeSubst1] <;> exact Decidable.em _

theorem substNumSelf (x : Nat) (p : L2.Form) : p.subst0 x (.var x)=p := by
  induction p <;> simp_all [L2.Form.subst0,PALogic.PAControls.term_subst_var_self]

theorem substSetSelf (X : Nat) (p : L2.Form) : p.subst1 X X=p := by
  induction p <;> simp_all [L2.Form.subst1]

theorem all0Self {x : Nat} {p : L2.Form} (d : D T Γ (.all0 x p)) : D T Γ p := by
  simpa only [substNumSelf] using all0Elim d (.var x) (safeNumSelf x p)

theorem all1Self {X : Nat} {p : L2.Form} (d : D T Γ (.all1 X p)) : D T Γ p := by
  simpa only [substSetSelf] using all1Elim d X (safeSetSelf X p)

theorem ex0Intro {x : Nat} {p : L2.Form} {s : Term} (safe : SafeSubst0 x s p)
    (d : D T Γ (p.subst0 x s)) : D T Γ (.ex0 x p) := by
  let H := under T Γ
  have a : D T Γ (.imp (.all0 x (.neg p)) (.neg (p.subst0 x s))) :=
    lift (.ax (.all0Elim x s (.neg p) safe))
  exact H.mp (H.contrapos a) (H.mp (H.dni _) d)

theorem ex1Intro {X Y : Nat} {p : L2.Form} (safe : SafeSubst1 X Y p)
    (d : D T Γ (p.subst1 X Y)) : D T Γ (.ex1 X p) := by
  let H := under T Γ
  have a : D T Γ (.imp (.all1 X (.neg p)) (.neg (p.subst1 X Y))) :=
    lift (.ax (.all1Elim X Y (.neg p) safe))
  exact H.mp (H.contrapos a) (H.mp (H.dni _) d)

theorem ex0Elim {x : Nat} {p q : L2.Form} (d : D T Γ (.ex0 x p))
    (branch : D T (Γ++[p]) q) (fresh : ∀ f∈Γ,x∉f.freeNumVars)
    (freshQ : x∉q.freeNumVars) : D T Γ q := by
  let H := under T Γ
  have contra : D T Γ (.imp (.neg q) (.neg p)) := H.contrapos (introImp branch)
  have a : D T (Γ++[.neg q]) (.neg p) :=
    mp (weaken contra (fun a ha=>List.mem_append_left _ ha)) (hyp (by simp))
  have b : D T (Γ++[.neg q]) (.all0 x (.neg p)) :=
    gen0 a (by
      intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact fresh f h
      · have eq : f=.neg q := by simpa using h
        subst f
        exact freshQ)
  exact H.mp (H.dne q) (H.mp (H.contrapos (introImp b)) d)

theorem ex1Elim {X : Nat} {p q : L2.Form} (d : D T Γ (.ex1 X p))
    (branch : D T (Γ++[p]) q) (fresh : ∀ f∈Γ,X∉f.freeSetVars)
    (freshQ : X∉q.freeSetVars) : D T Γ q := by
  let H := under T Γ
  have contra : D T Γ (.imp (.neg q) (.neg p)) := H.contrapos (introImp branch)
  have a : D T (Γ++[.neg q]) (.neg p) :=
    mp (weaken contra (fun a ha=>List.mem_append_left _ ha)) (hyp (by simp))
  have b : D T (Γ++[.neg q]) (.all1 X (.neg p)) :=
    gen1 a (by
      intro f hf
      rcases List.mem_append.mp hf with h|h
      · exact fresh f h
      · have eq : f=.neg q := by simpa using h
        subst f
        exact freshQ)
  exact H.mp (H.dne q) (H.mp (H.contrapos (introImp b)) d)

theorem induction {x : Nat} {p : L2.Form}
    (arith : IsArith p) (safe0 : SafeSubst0 x .zero p) (safeS : SafeSubst0 x (.succ (.var x)) p)
    (base : D T Γ (p.subst0 x .zero))
    (step : D T (Γ++[p]) (p.subst0 x (.succ (.var x))))
    (fresh : ∀ f∈Γ,x∉f.freeNumVars) : D T Γ (.all0 x p) := by
  have h : D T Γ (.all0 x (.imp p (p.subst0 x (.succ (.var x))))) := gen0 (introImp step) fresh
  exact mp (mp (lift (.ax (.ind x p arith safe0 safeS))) base) h

#print axioms gen0
#print axioms ex0Elim
#print axioms ex1Elim
#print axioms induction
end L2Logic.ACA0.Context
