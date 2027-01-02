import OrdinalAnalysisAdaptersAggregate436.EquationalPositionReadback
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk TypeConfluence

inductive Formed : Ty→Prop where
  | zero : Formed zero
  | one : Formed one
  | param (i:Nat):Formed (param i)
  | plus {a b}:Generated a→Generated b→Formed (plus a b)
  | product {a b}:Generated a→Generated b→Formed (product a b)
  | power {a}:Generated a→Formed (power a)
  | indexed {f}:(∀ n,Generated (.app f (num n)))→Formed (indexedSum f)

/-- Every generated expression has an equationally exposed ground
constructor with generated operands; no normalization theorem. -/
theorem generatedFormed {e:Ty}(h:Generated e):∃ v,TyEq e v∧Formed v:=by
  induction h with
  | zero=>exact ⟨_,.refl _,.zero⟩
  | one=>exact ⟨_,.refl _,.one⟩
  | param i=>exact ⟨_,.refl _,.param i⟩
  | plus ha hb _ _=>exact ⟨_,.refl _,.plus ha hb⟩
  | product ha hb _ _=>exact ⟨_,.refl _,.product ha hb⟩
  | power h _=>exact ⟨_,.refl _,.power h⟩
  | indexed h _=>exact ⟨_,.refl _,.indexed h⟩
  | eq h _ ih=>obtain ⟨v,e,p⟩:=ih;exact ⟨v,.trans (.symm h) e,p⟩

theorem generatedPlus {a b:Ty}(h:Generated (plus a b)):Generated a∧Generated b:=by
  obtain ⟨v,e,p⟩:=generatedFormed h
  cases p with
  | zero=>exact (noTagArr _ _ _ (.symm e)).elim
  | one=>exact (noTagArr _ _ _ (.symm e)).elim
  | param=>exact (noTagArr _ _ _ (.symm e)).elim
  | plus ha hb=>
    have q:TyEq (.arr a b) _ :=(taggedEq e).2
    have r:=(eqArrIff _ _ _ _).mp q
    exact ⟨.eq (.symm r.1) ha,.eq (.symm r.2) hb⟩
  | product _ _=>have q:2=3:=(taggedEq e).1;omega
  | power _=>have q:2=4:=(taggedEq e).1;omega
  | indexed _=>have q:2=5:=(taggedEq e).1;omega

theorem generatedProduct {a b:Ty}(h:Generated (product a b)):Generated a∧Generated b:=by
  obtain ⟨v,e,p⟩:=generatedFormed h
  cases p with
  | zero=>exact (noTagArr _ _ _ (.symm e)).elim
  | one=>exact (noTagArr _ _ _ (.symm e)).elim
  | param=>exact (noTagArr _ _ _ (.symm e)).elim
  | plus _ _=>have q:3=2:=(taggedEq e).1;omega
  | product ha hb=>
    have q:TyEq (.arr a b) _ :=(taggedEq e).2
    have r:=(eqArrIff _ _ _ _).mp q
    exact ⟨.eq (.symm r.1) ha,.eq (.symm r.2) hb⟩
  | power _=>have q:3=4:=(taggedEq e).1;omega
  | indexed _=>have q:3=5:=(taggedEq e).1;omega

theorem generatedPower {a:Ty}(h:Generated (power a)):Generated a:=by
  obtain ⟨v,e,p⟩:=generatedFormed h
  cases p with
  | zero=>exact (noTagArr _ _ _ (.symm e)).elim
  | one=>exact (noTagArr _ _ _ (.symm e)).elim
  | param=>exact (noTagArr _ _ _ (.symm e)).elim
  | plus _ _=>have q:4=2:=(taggedEq e).1;omega
  | product _ _=>have q:4=3:=(taggedEq e).1;omega
  | power ha=>exact .eq (.symm (taggedEq e).2) ha
  | indexed _=>have q:4=5:=(taggedEq e).1;omega

theorem generatedIndexed {f:Ty}(h:Generated (indexedSum f))(n:Nat):Generated (.app f (num n)):=by
  obtain ⟨v,e,p⟩:=generatedFormed h
  cases p with
  | zero=>exact (noTagArr _ _ _ (.symm e)).elim
  | one=>exact (noTagArr _ _ _ (.symm e)).elim
  | param=>exact (noTagArr _ _ _ (.symm e)).elim
  | plus _ _=>have q:5=2:=(taggedEq e).1;omega
  | product _ _=>have q:5=3:=(taggedEq e).1;omega
  | power _=>have q:5=4:=(taggedEq e).1;omega
  | indexed hf=>exact .eq (.symm (eqAppL (taggedEq e).2 _)) (hf n)

theorem lamMulti {t u:Ty}(h:Multi Par t u){k:Kind}{b:Ty}(ht:t=.lam k b):
    ∃ c,u=.lam k c:=by
  induction h generalizing b with
  | refl=>exact ⟨b,ht⟩
  | next h _ ih=>
    subst_vars
    cases h with | lam h=>exact ih rfl

theorem noLamTag (k:Kind)(b:Ty)(n:Nat):¬TyEq (.lam k b) (tag n):=by
  intro h
  obtain ⟨v,p,q⟩:=tyEqCommon h
  obtain ⟨c,e⟩:=lamMulti p rfl
  rw [tagMulti n q] at e
  cases e

theorem noLamArr (k:Kind)(b a c:Ty):¬TyEq (.lam k b) (.arr a c):=by
  intro h
  obtain ⟨v,p,q⟩:=tyEqCommon h
  obtain ⟨d,e⟩:=lamMulti p rfl
  obtain ⟨x,y,f,_,_⟩:=arrMulti q rfl
  rw [e] at f
  cases f

theorem noGeneratedLam (k:Kind)(b:Ty):¬Generated (.lam k b):=by
  intro h
  obtain ⟨v,e,p⟩:=generatedFormed h
  cases p with
  | zero=>exact noLamTag k b _ e
  | one=>exact noLamTag k b _ e
  | param=>exact noLamTag k b _ e
  | plus _ _=>exact noLamArr k b _ _ e
  | product _ _=>exact noLamArr k b _ _ e
  | power _=>exact noLamArr k b _ _ e
  | indexed _=>exact noLamArr k b _ _ e

#print axioms generatedFormed
#print axioms generatedIndexed
#print axioms noGeneratedLam
end NativeLongAsk.EquationalOrders
