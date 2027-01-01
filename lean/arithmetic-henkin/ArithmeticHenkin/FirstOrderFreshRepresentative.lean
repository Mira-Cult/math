import ArithmeticHenkin.FirstOrderNumberModel

/-! Arbitrary finite freshness for numerical term representatives.
The actual Henkin witness is forced to avoid the given names by a
finite conjunction of arithmetic tautologies mentioning them. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace L2Logic.ACA0.FirstOrder
open L2Logic.L2 PALogic.PAControls
open PALogic.Spec.PA (Term)
open L2Logic.ACA0.DefinableSets
variable {T : Form→Prop} (s : Seed T)

theorem Seed.hasExIntro {x:Nat}{p:Form}(t:Term)(h:SafeSubst0 x t p)(hp:s.Has (p.subst0 x t)):
    s.Has (.ex0 x p) := by
  apply (s.hasNeg _).mpr
  intro hall
  have n:=s.hasAllElim (p:=.neg p) hall t h
  exact s.hasClash hp n

def nameGuard : List Nat→Form
  | []=>.eq .zero .zero
  | x::xs=>.and (.eq (.var x) (.var x)) (nameGuard xs)

theorem nameGuardHas (xs:List Nat):s.Has (nameGuard xs):=by
  induction xs with
  | nil=>exact s.hasAx (.eqRefl .zero)
  | cons x xs ih=>exact (s.hasAnd _ _).mpr ⟨s.hasAx (.eqRefl (.var x)),ih⟩

theorem nameGuardSafe (xs:List Nat)(x:Nat)(t:Term):SafeSubst0 x t (nameGuard xs):=by
  induction xs with
  | nil=>trivial
  | cons i xs ih=>exact ⟨trivial,ih⟩

theorem nameGuardSubst (xs:List Nat)(x:Nat)(t:Term)(h:x∉xs):
    (nameGuard xs).subst0 x t=nameGuard xs:=by
  induction xs with
  | nil=>rfl
  | cons i xs ih=>
    simp only [List.mem_cons,not_or] at h
    simp [nameGuard,Form.and,Form.subst0,Term.subst,Ne.symm h.1,ih h.2]

theorem nameGuardVars (xs:List Nat)(x:Nat)(h:x∈xs):x∈(nameGuard xs).freeNumVars:=by
  induction xs with
  | nil=>contradiction
  | cons i xs ih=>
    simp only [nameGuard,Form.and,Form.freeNumVars,Term.vars,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    rcases List.mem_cons.mp h with rfl|h
    · exact .inl (.inl rfl)
    · exact .inr (ih h)

theorem freshRepresentative (m:Number s) (avoid:List Nat):
    ∃ y,y∉avoid ∧ mkNumber s (.var y)=m:=by
  let t:=representative s m
  let x:=freshVar (t.vars++avoid)
  have ht:x∉t.vars:=fun h=>freshVar_not_mem _ (List.mem_append_left _ h)
  have ha:x∉avoid:=fun h=>freshVar_not_mem _ (List.mem_append_right _ h)
  let C:=nameGuard avoid
  let p:=Form.and (.eq (.var x) t) C
  have e (w:Term):p.subst0 x w=.and (.eq w t) C:=by
    simp only [p,Form.and,Form.subst0,Term.subst,ite_true,term_subst_of_not_mem _ _ _ ht,
      show C.subst0 x w=C from nameGuardSubst avoid x w ha]
  have safe (w:Term):SafeSubst0 x w p:=⟨trivial,nameGuardSafe avoid x w⟩
  have h:s.Has (.ex0 x p):=by
    apply s.hasExIntro t (safe t)
    rw [e]
    exact (s.hasAnd _ _).mpr ⟨s.hasAx (.eqRefl t),nameGuardHas s avoid⟩
  obtain ⟨y,_,fresh,_,w⟩:=s.hasWitness h
  rw [e] at w
  have eq:mkNumber s (.var y)=mkNumber s t:=(numberEqual s _ _).mpr ((s.hasAnd _ _).mp w).1
  refine ⟨y,?_,eq.trans (representativeExact s m)⟩
  intro hy
  apply fresh
  exact List.mem_append_right _ (nameGuardVars avoid y hy)

#print axioms freshRepresentative
end L2Logic.ACA0.FirstOrder
