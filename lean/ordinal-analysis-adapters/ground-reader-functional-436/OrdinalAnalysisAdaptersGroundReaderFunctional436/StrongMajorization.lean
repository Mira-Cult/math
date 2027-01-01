import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLSimple
set_option autoImplicit false
namespace Ground.Elementary
open Functional

/-- Howard-Bezem strong majorization on the actual finite arrow types.
The right argument is itself monotone on all majorization comparisons. -/
def Strong : (A : Ty)→Denote A→Denote A→Prop
  | .nat,x,y=>x≤y
  | .arr a b,f,g=>∀ x y,Strong a x y→Strong b (f x) (g y) ∧ Strong b (g x) (g y)

theorem strongRight {A : Ty} {x y : Denote A} (h : Strong A x y) : Strong A y y := by
  cases A with
  | nat=>exact Nat.le_refl _
  | arr a b=>exact fun u v huv=>⟨(h u v huv).2,(h u v huv).2⟩

theorem strongTrans {A : Ty} {x y z : Denote A}
    (h : Strong A x y) (k : Strong A y z) : Strong A x z := by
  induction A with
  | nat=>exact Nat.le_trans h k
  | arr a b ia ib=>
    intro u v huv
    exact ⟨ib (h u v huv).1 (k v v (strongRight huv)).1,(k u v huv).2⟩

theorem strongApp {A B : Ty} {f g : Denote (.arr A B)} {a b : Denote A}
    (hf : Strong (.arr A B) f g) (ha : Strong A a b) : Strong B (f a) (g b) :=
  (hf a b ha).1

def StrongEnv {Γ : List Ty} (ρ δ : DEnv Γ) : Prop :=
  ∀ {A} (i : Var Γ A),Strong A (ρ i) (δ i)
theorem strongEnvRight {Γ : List Ty} {ρ δ : DEnv Γ} (h : StrongEnv ρ δ) : StrongEnv δ δ :=
  fun {_} i=>strongRight (h i)
theorem strongEnvExtend {Γ : List Ty} {A : Ty} {ρ δ : DEnv Γ} {x y : Denote A}
    (h : StrongEnv ρ δ) (ha : Strong A x y) : StrongEnv (extendD ρ x) (extendD δ y) := by
  intro B i
  cases i with
  | here=>exact ha
  | there i=>exact h i

def StrongValues : {xs : List Ty}→Values xs→Values xs→Prop
  | _,.nil,.nil=>True
  | _,@Values.cons A _ a as,.cons b bs=>Strong A a b ∧ StrongValues as bs

theorem strongCallOne {A : Ty} (xs : List Ty)
    {f g : Denote (arrows xs A)} {x y : Values xs}
    (hf : Strong (arrows xs A) f g) (h : StrongValues x y) :
    Strong A (Values.callOne xs f x) (Values.callOne xs g y) := by
  induction xs with
  | nil=>cases x;cases y;exact hf
  | cons a as ih=>
    cases x with
    | cons u us=>
      cases y with
      | cons v vs=>exact ih (strongApp hf h.1) h.2

theorem strongCall (xs ys : List Ty) {f g : Values (ys.map (arrows xs))} {x y : Values xs}
    (hf : StrongValues f g) (h : StrongValues x y) :
    StrongValues (Values.call xs ys f x) (Values.call xs ys g y) := by
  induction ys with
  | nil=>trivial
  | cons a as ih=>
    cases f with
    | cons u us=>
      cases g with
      | cons v vs=>exact ⟨strongCallOne xs hf.1 h,ih hf.2⟩

#print axioms strongTrans
#print axioms strongCall
end Ground.Elementary
