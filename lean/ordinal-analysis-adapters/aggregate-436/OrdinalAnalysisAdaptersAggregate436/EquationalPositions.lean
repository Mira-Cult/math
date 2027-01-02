import EquationalGround
import OrdinalAnalysis.OperatorArithmetic
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk TypeConfluence OrdinalAnalysis

/-- Bare finite position syntax; no computation result or rank
is an address field. -/
inductive Position where
  | unit
  | base (i n:Nat)
  | left (p:Position)
  | right (p:Position)
  | pair (a b:Position)
  | word (xs:List Position)
  | index (n:Nat) (p:Position)

/-- The same structural comparison is used for every expression.
Its restriction to the admitted positions is a strict linear order. -/
inductive Before (R:Nat→Nat→Nat→Prop):Position→Position→Prop where
  | base {i a b}:R i a b→Before R (.base i a) (.base i b)
  | left {a b}:Before R a b→Before R (.left a) (.left b)
  | right {a b}:Before R a b→Before R (.right a) (.right b)
  | across {a b}:Before R (.left a) (.right b)
  | pairR {a b c d}:Before R b d→Before R (.pair a b) (.pair c d)
  | pairL {a b c}:Before R a c→Before R (.pair a b) (.pair c b)
  | word {xs ys}:List.Lex (Before R) xs ys→Before R (.word xs) (.word ys)
  | indexN {n m a b}:n<m→Before R (.index n a) (.index m b)
  | indexP {n a b}:Before R a b→Before R (.index n a) (.index n b)

/-- Address formation needs finite constructor equations. A selected
indexed-sum child uses the ordinary expression application to the numeral,
not a query, proof code, or execution trace. -/
inductive Valid (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop):Ty→Position→Prop where
  | unit {e}:TyEq e one→Valid P R e .unit
  | base {e i n}:TyEq e (param i)→P i n→Valid P R e (.base i n)
  | left {e a b x}:TyEq e (plus a b)→Valid P R a x→Valid P R e (.left x)
  | right {e a b x}:TyEq e (plus a b)→Valid P R b x→Valid P R e (.right x)
  | pair {e a b x y}:TyEq e (product a b)→Valid P R a x→Valid P R b y→Valid P R e (.pair x y)
  | word {e a xs}:TyEq e (power a)→(∀ x∈xs,Valid P R a x)→xs.Pairwise (fun x y=>¬Before R x y)→Valid P R e (.word xs)
  | index {e f n x}:TyEq e (indexedSum f)→Valid P R (.app f (num n)) x→Valid P R e (.index n x)

theorem validEq {P:Nat→Nat→Prop}{R:Nat→Nat→Nat→Prop}{a b:Ty}{x:Position}
    (eq:TyEq a b):(Valid P R a x↔Valid P R b x):=by
  have transport {a b:Ty}(eq:TyEq a b)(h:Valid P R a x):Valid P R b x:=by
    cases h with
    | unit h=>exact .unit (.trans (.symm eq) h)
    | base h v=>exact .base (.trans (.symm eq) h) v
    | left h v=>exact .left (.trans (.symm eq) h) v
    | right h v=>exact .right (.trans (.symm eq) h) v
    | pair h v w=>exact .pair (.trans (.symm eq) h) v w
    | word h v w=>exact .word (.trans (.symm eq) h) v w
    | index h v=>exact .index (.trans (.symm eq) h) v
  exact ⟨transport eq,transport (.symm eq)⟩

theorem noTagArr (n:Nat)(a b:Ty):¬TyEq (tag n) (.arr a b):=by
  intro h
  obtain ⟨z,p,q⟩:=tyEqCommon h
  obtain ⟨x,y,e,_,_⟩:=arrMulti q rfl
  rw [tagMulti n p] at e
  cases e

theorem taggedEq {n m:Nat}{a b:Ty}(h:TyEq (.arr (tag n) a) (.arr (tag m) b)):
    n=m∧TyEq a b:=
  let p:=(eqArrIff _ _ _ _).mp h
  ⟨(tagEqIff _ _).mp p.1,p.2⟩

theorem noZero {P:Nat→Nat→Prop}{R:Nat→Nat→Nat→Prop}{p:Position}:¬Valid P R zero p:=by
  intro h
  cases h with
  | unit h=>exact Nat.zero_ne_one ((tagEqIff _ _).mp h)
  | base h v=>exact (by omega : (0:Nat)≠6+_) ((tagEqIff _ _).mp h)
  | left h _=>exact noTagArr _ _ _ h
  | right h _=>exact noTagArr _ _ _ h
  | pair h _ _=>exact noTagArr _ _ _ h
  | word h _ _=>exact noTagArr _ _ _ h
  | index h _=>exact noTagArr _ _ _ h

abbrev Domain (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop)(e:Ty):= {p:Position // Valid P R e p}
abbrev domainLT (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop)(e:Ty)(a b:Domain P R e):Prop:=Before R a.val b.val

#print axioms validEq
#print axioms noZero
end NativeLongAsk.EquationalOrders
