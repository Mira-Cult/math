import OpenTraversalTag
import OrdinalAnalysisAdaptersAggregate436.OpenAggregateDecision

/-! Shape-only admission is independent of the two finite receipt
presentations. The actual evaluator and actual traversal will be
connected through this common coordinate relation. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis

inductive Coord (k : Nat) : Shape→Address→Prop where
  | atom (i : Nat) : i<k → Coord k .atom (.indexed (2*i) .unit)
  | one : Coord k .one .unit
  | left {a b : Shape} {u : Address} : Coord k a u → Coord k (.add a b) (.left u)
  | right {a b : Shape} {u : Address} : Coord k b u → Coord k (.add a b) (.right u)
  | product {a b : Shape} {u v : Address} : Coord k b u → Coord k a v → Coord k (.product a b) (.product u v)
  | exp {a : Shape} {xs : List Address} :
      (∀ x∈xs,Coord k a x) → xs.Pairwise (fun x y=>Address.before x y=false) →
      Coord k (.exp a) (Address.exponent xs)
  | indexed {f : Nat→Shape} {n : Nat} {a : Address} :
      Coord k (f n) a → Coord k (.indexed f) (.indexed (2*n+1) a)

theorem ShapeMeaning.coordExact {v : Value} {s : Shape} (h : ShapeMeaning v s) (k : Nat) :
    ∀ a,Coord k s a ↔ OpenAdmits k v a := by
  induction h with
  | zero=>intro a;constructor <;> intro h <;> cases h
  | atom=>
    intro a;constructor
    · intro h;cases h with | atom i hi=>exact .atom i hi
    · intro h;cases h with
      | atom i hi=>exact .atom i hi
      | left h=>cases h
      | right h=>cases h
  | one=>intro a;constructor <;> intro h <;> cases h <;> constructor
  | add ha hb ia ib=>
    intro a;constructor
    · intro h;cases h with
      | left h=>exact .left ((ia _).mp h)
      | right h=>exact .right ((ib _).mp h)
    · intro h;cases h with
      | atom _ _=>cases ha
      | left h=>exact .left ((ia _).mpr h)
      | right h=>exact .right ((ib _).mpr h)
  | product ha hb ia ib=>
    intro a;constructor
    · intro h;cases h with | product h₁ h₂=>exact .product ((ib _).mp h₁) ((ia _).mp h₂)
    · intro h;cases h with | product h₁ h₂=>exact .product ((ib _).mpr h₁) ((ia _).mpr h₂)
  | exp ha ia=>
    intro a;constructor
    · intro h;cases h with | exp h hs=>exact .exponent (fun x hx=>(ia _).mp (h x hx)) hs
    · intro h;cases h with | exponent h hs=>exact .exp (fun x hx=>(ia _).mpr (h x hx)) hs
  | indexed hr hs ih=>
    intro a;constructor
    · intro h;cases h with | indexed h=>exact .indexed (hr _) ((ih _ _).mp h)
    · intro h;cases h with
      | indexed hr' h=>
        have e:=Run.unique hr' (hr _)
        exact .indexed ((ih _ _).mpr (e ▸ h))

#print axioms ShapeMeaning.coordExact
end NativeLongAsk.OrderSemantic.OpenAggregate
