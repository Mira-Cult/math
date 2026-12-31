import ArithmeticHenkin.LogicalDiagram
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 L2Logic.ACA0.Context
variable {T:Form→Prop}(Dg:LogicalDiagram T)
theorem LogicalDiagram.imp {p q:Form}:Dg.Has (.imp p q)↔(Dg.Has p→Dg.Has q):=by
  refine ⟨Dg.mp,?_⟩
  intro h
  by_cases hp:Dg.Has p
  · exact Dg.mp (Dg.proof ((under T []).k1 q p)) (h hp)
  · exact Dg.mp (Dg.proof ((under T []).ex_falso p q)) ((Dg.neg p).mpr hp)

theorem LogicalDiagram.iffDerivation {p q:Form}
    (h:∀ Γ,D T Γ p↔D T Γ q):Dg.Has p↔Dg.Has q:=by
  constructor
  · intro d
    exact Dg.apply ((h [p]).mp (hyp (by simp))) (by intro a ha;have e:a=p:=List.mem_singleton.mp ha;rw [e];exact d)
  · intro d
    exact Dg.apply ((h [q]).mpr (hyp (by simp))) (by intro a ha;have e:a=q:=List.mem_singleton.mp ha;rw [e];exact d)

theorem LogicalDiagram.counter {x:Nat}{p:Form}(h:¬Dg.Has (.all0 x p)):
    ∃ y,x≠y ∧ y∉p.freeNumVars ∧ y∉boundNums p ∧ ¬Dg.Has (p.subst0 x (.var y)):=by
  have d:=allCongr (T:=T) x ((under T []).dne p)
  have e : Dg.Has (.ex0 x (.neg p)) :=
    Dg.mp (Dg.proof ((under T []).contrapos d)) ((Dg.neg _).mpr h)
  obtain ⟨y,xy,hy,hb,q⟩:=Dg.witness e
  exact ⟨y,xy,hy,hb,(Dg.neg _).mp q⟩

end L2Logic.ACA0.ArithmeticHenkin
