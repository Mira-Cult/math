import L2Logic.AlphaEquivalence

/-! Minimal propositional closure and arithmetic Henkin witnesses for
actual L2 derivations. This is a reusable interface between syntactic
consistency saturation and term-model construction. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2
open PALogic.Spec.PA (Term)
open L2Logic.ACA0.Context
structure LogicalDiagram (T:Form→Prop) where
  Has : Form→Prop
  proof : ∀ {p}, D T [] p→Has p
  mp : ∀ {p q}, Has (.imp p q)→Has p→Has q
  neg : ∀ p, Has (.neg p)↔¬Has p
  witness : ∀ {x p}, Has (.ex0 x p)→∃ y,x≠y ∧ y∉p.freeNumVars ∧
    y∉boundNums p ∧ Has (p.subst0 x (.var y))

variable {T:Form→Prop}(Dg:LogicalDiagram T)
theorem LogicalDiagram.apply {Γ:List Form}{p:Form}(d:D T Γ p)
    (h:∀ a∈Γ,Dg.Has a):Dg.Has p:=by
  have peel : ∀ Γ : List Form, Dg.Has (close T Γ p) → (∀ a∈Γ,Dg.Has a) → Dg.Has p := by
    intro Γ; induction Γ with
    | nil => intro h _;exact h
    | cons a Γ ih=>intro e h;exact ih (Dg.mp e (h a (by simp))) (fun b hb=>h b (List.mem_cons_of_mem _ hb))
  exact peel Γ (Dg.proof d) h

theorem LogicalDiagram.clash {p:Form}(a:Dg.Has p)(b:Dg.Has (.neg p)):False:=
  (Dg.neg p).mp b a
theorem LogicalDiagram.and {p q:Form}:Dg.Has (.and p q)↔Dg.Has p∧Dg.Has q:=by
  refine ⟨fun h=>⟨Dg.mp (Dg.proof ((under T []).and_left p q)) h,
    Dg.mp (Dg.proof ((under T []).and_right p q)) h⟩,?_⟩
  rintro ⟨hp,hq⟩
  apply (Dg.neg _).mpr
  intro e
  exact Dg.clash hq (Dg.mp e hp)
end L2Logic.ACA0.ArithmeticHenkin
