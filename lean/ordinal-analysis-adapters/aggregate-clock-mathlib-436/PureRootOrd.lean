import OrdinalAnalysisAdaptersAggregate436.PureSwitchSum
import NativeConcreteOrdinal
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrderGradedTyping OrderPotential OrderFormation OrdinalAnalysis Ordinal Aperture.Bridge
open NativeQuery.NativeAnnotationErasure
noncomputable section

structure RootExpr (g : Nat) where
  term : Term
  typed : GTyped g [.star] primitiveContext term I
  pure : Pure term

theorem rootKindOK (g : Nat) : ContextOK g [.star] := by
  intro i k h
  have hh := List.mem_of_getElem? h
  simp at hh
  subst k
  exact allowedStar g

theorem rootContextOK (g : Nat) : ContextTypes g [.star] primitiveContext := by
  intro i a h
  have hh:=List.mem_of_getElem? h
  have hi:=rootIGraded g
  have hn:=cnGraded g [.star]
  simp [primitiveContext] at hh
  rcases hh with hh|hh|hh|hh
  · subst a;exact hi
  · subst a;exact .arr hi (.arr hi hi)
  · subst a;exact .arr hi hi
  · subst a;exact .arr (.arr hn hi) hi

theorem RootExpr.tree {g : Nat} (t : RootExpr g) : TreeRep g root t.term :=
  pureGradedTree t.typed t.pure (rootKindOK g) (rootContextOK g)
theorem RootExpr.runMeaning {g : Nat} (t : RootExpr g) :
    ∃ v A,Eval t.term primitiveEnv v ∧ Meaning v A := by
  obtain ⟨d,hd⟩:=t.tree
  obtain ⟨v,A,hv,ha⟩:=sourceRunMeaning ((semanticAlgebra g).evaluateTree d)
  change ((semanticAlgebra g).evaluateTree d).term=t.term at hd
  rw [hd] at hv
  exact ⟨v,A,hv,ha⟩
def RootExpr.value {g : Nat} (t : RootExpr g) : Value:=Classical.choose t.runMeaning
def RootExpr.order {g : Nat} (t : RootExpr g) : RelationalOrder.{0}:=Classical.choose (Classical.choose_spec t.runMeaning)
theorem RootExpr.eval {g : Nat} (t : RootExpr g) : Eval t.term primitiveEnv t.value :=
  (Classical.choose_spec (Classical.choose_spec t.runMeaning)).1
theorem RootExpr.meaning {g : Nat} (t : RootExpr g) : Meaning t.value t.order :=
  (Classical.choose_spec (Classical.choose_spec t.runMeaning)).2
theorem RootExpr.wo {g : Nat} (t : RootExpr g) : IsWellOrder t.order.Carrier t.order.lt where
  wf:=t.meaning.wf
  trichotomous a b e f := by
    rcases t.order.total a b with eq|lt|gt
    · exact eq
    · exact (e lt).elim
    · exact (f gt).elim
def RootExpr.ord {g : Nat} (t : RootExpr g) : Ordinal.{0} :=
  letI:=t.wo
  Ordinal.type t.order.lt
def RootExpr.names {g : Nat} (t : RootExpr g) : AddressRep t.value t.order :=
  Classical.choice t.meaning.addressRep

def switchRoot {g : Nat} (p : PR 2) (c : Nat) (t : RootExpr g) : RootExpr g :=
  ⟨switchSum p c t.term,switchG t.typed p c,switchPure t.pure p c⟩

theorem switchRootValue {g : Nat} (p : PR 2) (c : Nat) (t : RootExpr g) :
    (switchRoot p c t).value=.indexed (switchGenerator p c t.term) :=
  Run.unique (switchRoot p c t).eval (switchEval p c t.term)

theorem switchRootAdmits {g : Nat} (p : PR 2) (c : Nat) (t : RootExpr g) (a : Address) :
    Admits (switchRoot p c t).value a ↔ SwitchPosition p c t.value a := by
  rw [switchRootValue]
  exact switchAdmits t.eval p c a

theorem addressOrdLe {g : Nat} (a b : RootExpr g) (f : Address→Address)
    (hv : ∀ x,Admits a.value x→Admits b.value (f x))
    (hi : ∀ x y,Admits a.value x→Admits a.value y→f x=f y→x=y)
    (hc : ∀ x y,Admits a.value x→Admits a.value y→
      (Address.before (f x) (f y)=true ↔ Address.before x y=true)) :
    a.ord≤b.ord := by
  let A:=a.names;let B:=b.names
  let z (x : a.order.Carrier):b.order.Carrier := Classical.choose (B.complete _ (hv _ (A.valid x)))
  have hz (x : a.order.Carrier):B.name (z x)=f (A.name x):=Classical.choose_spec (B.complete _ (hv _ (A.valid x)))
  let h : RelEmbedding a.order.lt b.order.lt :=
    ⟨⟨z,fun {x y} eq=>A.injective x y (hi _ _ (A.valid x) (A.valid y) ((hz x).symm.trans ((congrArg B.name eq).trans (hz y))))⟩,
      fun {x y}=>by
        change b.order.lt (z x) (z y) ↔ a.order.lt x y
        rw [←A.exact,←B.exact,hz,hz]
        exact hc _ _ (A.valid x) (A.valid y)⟩
  letI:=a.wo
  letI:=b.wo
  exact h.ordinal_type_le

#print axioms RootExpr.runMeaning
#print axioms switchRootAdmits
#print axioms addressOrdLe
end
end NativeLongAsk.OrderSemantic
