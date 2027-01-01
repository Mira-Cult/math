import OrdinalAnalysisAdaptersPASchematic436.SchemaDerives
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Schematic.Exists
open PALogic.Spec.PA L2Logic.L2
def Axiom (p : L2Logic.L2.Form) : Prop := Nonempty (Schematic.Axiom p)
namespace Axiom
theorem k1   (p q : L2Logic.L2.Form) : Axiom (.imp p (.imp q p)) := ⟨Schematic.Axiom.k1 p q⟩
theorem k2   (p q r : L2Logic.L2.Form) : Axiom (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r))) := ⟨Schematic.Axiom.k2 p q r⟩
theorem k3   (p q : L2Logic.L2.Form) : Axiom (.imp (.imp (.neg q) (.neg p)) (.imp p q)) := ⟨Schematic.Axiom.k3 p q⟩
theorem all0Dist (x : Nat) (p q : L2Logic.L2.Form) : Axiom (.imp (.all0 x (.imp p q)) (.imp (.all0 x p) (.all0 x q))) := ⟨Schematic.Axiom.all0Dist x p q⟩
theorem all0Vacuous (x : Nat) (p : L2Logic.L2.Form) (hx : x ∉ p.freeNumVars) : Axiom (.imp p (.all0 x p)) := ⟨Schematic.Axiom.all0Vacuous x p hx⟩
theorem all0Elim (x : Nat) (t : Term) (p : L2Logic.L2.Form) (h : SafeSubst0 x t p) : Axiom (.imp (.all0 x p) (p.subst0 x t)) := ⟨Schematic.Axiom.all0Elim x t p h⟩
theorem all1Dist (X : Nat) (p q : L2Logic.L2.Form) : Axiom (.imp (.all1 X (.imp p q)) (.imp (.all1 X p) (.all1 X q))) := ⟨Schematic.Axiom.all1Dist X p q⟩
theorem all1Vacuous (X : Nat) (p : L2Logic.L2.Form) (hX : X ∉ p.freeSetVars) : Axiom (.imp p (.all1 X p)) := ⟨Schematic.Axiom.all1Vacuous X p hX⟩
theorem all1Elim (X Y : Nat) (p : L2Logic.L2.Form) (h : SafeSubst1 X Y p) : Axiom (.imp (.all1 X p) (p.subst1 X Y)) := ⟨Schematic.Axiom.all1Elim X Y p h⟩
theorem eqRefl (t : Term) : Axiom (.eq t t) := ⟨Schematic.Axiom.eqRefl t⟩
theorem eqSubst (x : Nat) (t u : Term) (p : L2Logic.L2.Form) (ht : SafeSubst0 x t p) (hu : SafeSubst0 x u p) : Axiom (.imp (.eq t u) (.imp (p.subst0 x t) (p.subst0 x u))) := ⟨Schematic.Axiom.eqSubst x t u p ht hu⟩
theorem pa1 (t : Term) : Axiom (.neg (.eq (.succ t) .zero)) := ⟨Schematic.Axiom.pa1 t⟩
theorem pa2 (t u : Term) : Axiom (.imp (.eq (.succ t) (.succ u)) (.eq t u)) := ⟨Schematic.Axiom.pa2 t u⟩
theorem pa3 (t : Term) : Axiom (.eq (.add t .zero) t) := ⟨Schematic.Axiom.pa3 t⟩
theorem pa4 (t u : Term) : Axiom (.eq (.add t (.succ u)) (.succ (.add t u))) := ⟨Schematic.Axiom.pa4 t u⟩
theorem pa5 (t : Term) : Axiom (.eq (.mul t .zero) .zero) := ⟨Schematic.Axiom.pa5 t⟩
theorem pa6 (t u : Term) : Axiom (.eq (.mul t (.succ u)) (.add (.mul t u) t)) := ⟨Schematic.Axiom.pa6 t u⟩
theorem ltZero (t : Term) : Axiom (.neg (.lt t .zero)) := ⟨Schematic.Axiom.ltZero t⟩
theorem ltSucc (t u : Term) : Axiom (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u))) := ⟨Schematic.Axiom.ltSucc t u⟩
theorem ind (x : Nat) (p : L2Logic.L2.Form) (_arith : IsArith p) (h0 : SafeSubst0 x .zero p) (hs : SafeSubst0 x (.succ (.var x)) p) : Axiom (L2Logic.L2.inductionAx x p) := ⟨Schematic.Axiom.ind x p h0 hs⟩
end Axiom

def Derives (T : L2Logic.L2.Form→Prop) (p : L2Logic.L2.Form) : Prop :=
  (∀ q,T q→Nonempty (Schematic.Derives q)) → Nonempty (Schematic.Derives p)
namespace Derives
variable {T : L2Logic.L2.Form→Prop}
theorem ax {p : L2Logic.L2.Form} (d : Axiom p) : Derives T p := by intro _;obtain ⟨a⟩:=d;exact ⟨.ax a⟩
theorem extra {p : L2Logic.L2.Form} (d : T p) : Derives T p := fun h=>h p d
theorem mp {p q : L2Logic.L2.Form} (d : Derives T (.imp p q)) (a : Derives T p) : Derives T q := by
  intro h;obtain ⟨f⟩:=d h;obtain ⟨x⟩:=a h;exact ⟨.mp f x⟩
theorem gen0 (x : Nat) {p : L2Logic.L2.Form} (d : Derives T p) : Derives T (.all0 x p) := by
  intro h;obtain ⟨a⟩:=d h;exact ⟨.gen0 x a⟩
theorem gen1 (X : Nat) {p : L2Logic.L2.Form} (d : Derives T p) : Derives T (.all1 X p) := by
  intro h;obtain ⟨a⟩:=d h;exact ⟨.gen1 X a⟩
end Derives
end PALogic.Schematic.Exists
