import OrdinalAnalysisAdaptersAggregate436.EquationalPositions
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk OrdinalAnalysis
variable {P:Nat→Nat→Prop}{R:Nat→Nat→Nat→Prop}

theorem validOne {x:Position}:Valid P R one x↔x=.unit:=by
  constructor
  · intro h
    cases h with
    | unit=>rfl
    | base h _=>have e:1=6+_:=(tagEqIff _ _).mp h;omega
    | left h _=>exact (noTagArr _ _ _ h).elim
    | right h _=>exact (noTagArr _ _ _ h).elim
    | pair h _ _=>exact (noTagArr _ _ _ h).elim
    | word h _ _=>exact (noTagArr _ _ _ h).elim
    | index h _=>exact (noTagArr _ _ _ h).elim
  · rintro rfl;exact .unit (.refl _)

theorem validParam {i:Nat}{x:Position}:Valid P R (param i) x↔∃ n,x=.base i n∧P i n:=by
  constructor
  · intro h
    cases h with
    | unit h=>have e:6+i=1:=(tagEqIff _ _).mp h;omega
    | base h hn=>
      have e:6+i=6+_:=(tagEqIff _ _).mp h
      have eq:=Nat.add_left_cancel e
      subst_vars
      exact ⟨_,rfl,hn⟩
    | left h _=>exact (noTagArr _ _ _ h).elim
    | right h _=>exact (noTagArr _ _ _ h).elim
    | pair h _ _=>exact (noTagArr _ _ _ h).elim
    | word h _ _=>exact (noTagArr _ _ _ h).elim
    | index h _=>exact (noTagArr _ _ _ h).elim
  · rintro ⟨n,rfl,h⟩;exact .base (.refl _) h

theorem validPlus {a b:Ty}{x:Position}:Valid P R (plus a b) x↔
    (∃ y,x=.left y∧Valid P R a y)∨(∃ y,x=.right y∧Valid P R b y):=by
  constructor
  · intro h
    cases h with
    | unit h=>exact (noTagArr _ _ _ (.symm h)).elim
    | base h _=>exact (noTagArr _ _ _ (.symm h)).elim
    | left h v=>
      have e:TyEq (.arr a b) _ :=(taggedEq h).2
      exact Or.inl ⟨_,rfl,(validEq ((eqArrIff _ _ _ _).mp e).1).mpr v⟩
    | right h v=>
      have e:TyEq (.arr a b) _ :=(taggedEq h).2
      exact Or.inr ⟨_,rfl,(validEq ((eqArrIff _ _ _ _).mp e).2).mpr v⟩
    | pair h _ _=>have e:2=3:=(taggedEq h).1;omega
    | word h _ _=>have e:2=4:=(taggedEq h).1;omega
    | index h _=>have e:2=5:=(taggedEq h).1;omega
  · rintro (⟨y,rfl,h⟩|⟨y,rfl,h⟩)
    · exact .left (.refl _) h
    · exact .right (.refl _) h

theorem validProduct {a b:Ty}{x:Position}:Valid P R (product a b) x↔
    ∃ u v,x=.pair u v∧Valid P R a u∧Valid P R b v:=by
  constructor
  · intro h
    cases h with
    | unit h=>exact (noTagArr _ _ _ (.symm h)).elim
    | base h _=>exact (noTagArr _ _ _ (.symm h)).elim
    | left h _=>have e:3=2:=(taggedEq h).1;omega
    | right h _=>have e:3=2:=(taggedEq h).1;omega
    | pair h v w=>
      have e:TyEq (.arr a b) _ :=(taggedEq h).2
      exact ⟨_,_,rfl,(validEq ((eqArrIff _ _ _ _).mp e).1).mpr v,
        (validEq ((eqArrIff _ _ _ _).mp e).2).mpr w⟩
    | word h _ _=>have e:3=4:=(taggedEq h).1;omega
    | index h _=>have e:3=5:=(taggedEq h).1;omega
  · rintro ⟨u,v,rfl,hu,hv⟩;exact .pair (.refl _) hu hv

theorem validPower {a:Ty}{x:Position}:Valid P R (power a) x↔
    ∃ xs,x=.word xs∧(∀ y∈xs,Valid P R a y)∧xs.Pairwise (fun u v=>¬Before R u v):=by
  constructor
  · intro h
    cases h with
    | unit h=>exact (noTagArr _ _ _ (.symm h)).elim
    | base h _=>exact (noTagArr _ _ _ (.symm h)).elim
    | left h _=>have e:4=2:=(taggedEq h).1;omega
    | right h _=>have e:4=2:=(taggedEq h).1;omega
    | pair h _ _=>have e:4=3:=(taggedEq h).1;omega
    | word h v w=>exact ⟨_,rfl,(fun y hy=>(validEq (taggedEq h).2).mpr (v y hy)),w⟩
    | index h _=>have e:4=5:=(taggedEq h).1;omega
  · rintro ⟨xs,rfl,h,w⟩;exact .word (.refl _) h w

theorem validIndexed {f:Ty}{x:Position}:Valid P R (indexedSum f) x↔
    ∃ n y,x=.index n y∧Valid P R (.app f (num n)) y:=by
  constructor
  · intro h
    cases h with
    | unit h=>exact (noTagArr _ _ _ (.symm h)).elim
    | base h _=>exact (noTagArr _ _ _ (.symm h)).elim
    | left h _=>have e:5=2:=(taggedEq h).1;omega
    | right h _=>have e:5=2:=(taggedEq h).1;omega
    | pair h _ _=>have e:5=3:=(taggedEq h).1;omega
    | word h _ _=>have e:5=4:=(taggedEq h).1;omega
    | index h v=>exact ⟨_,_,rfl,(validEq (eqAppL (taggedEq h).2 _)).mpr v⟩
  · rintro ⟨n,y,rfl,h⟩;exact .index (.refl _) h

#print axioms validPlus
#print axioms validProduct
#print axioms validPower
#print axioms validIndexed
end NativeLongAsk.EquationalOrders
