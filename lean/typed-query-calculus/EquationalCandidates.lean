import EquationalCore
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk TypeDenotation OrderFormation OrderPotential OrderGradedTyping

/-- Proper semantic data are beta-saturated predicates on finite
formal expressions. No execution, dialogue, or rank appears. -/
structure Candidate where
  holds : Ty→Prop
  saturated : ∀ {a b}, TyEq a b → holds a → holds b

def arrow (A B:Candidate):Candidate where
  holds f:=∀ a,A.holds a→B.holds (.app f a)
  saturated e h a ha:=B.saturated (eqAppL e a) (h a ha)

def universal (k:Kind)(F:KindCarrier Candidate k→Candidate):Candidate where
  holds t:=∀ X,(F X).holds t
  saturated e h X:=(F X).saturated e (h X)

def algebra : TypeAlgebra where
  proper:=Candidate
  dummy:=⟨fun _=>False,fun _ h=>h⟩
  arrow:=arrow
  universal:=universal

abbrev Env := List (Any algebra)

def Realizes (e:Env)(Γ:List Ty)(σ:Nat→Ty):Prop:=
  ∀ i A,Γ[i]?=some A→∃ P:Candidate,Denote algebra e A ⟨.star,P⟩∧P.holds (σ i)

def consSub (x:Ty)(σ:Nat→Ty):Nat→Ty
  | 0=>x
  | n+1=>σ n

theorem betaSub (t x:Ty)(σ:Nat→Ty):
    (t.sub (Ty.upSub σ)).plug x=t.sub (consSub x σ):=by
  unfold Ty.plug
  rw [Ty.sub_comp]
  congr 1
  funext i
  cases i with
  | zero=>rfl
  | succ i=>exact Ty.plug_lift _ _

theorem realizesCons {e:Env}{Γ:List Ty}{σ:Nat→Ty}{A x:Ty}{P:Candidate}
    (h:Realizes e Γ σ)(d:Denote algebra e A ⟨.star,P⟩)(hx:P.holds x):
    Realizes e (A::Γ) (consSub x σ):=by
  intro i B hi
  cases i with
  | zero=>simp at hi;subst B;exact ⟨P,d,hx⟩
  | succ i=>exact h i B hi

theorem realizesWeak {e:Env}{Γ:List Ty}{σ:Nat→Ty}(h:Realizes e Γ σ)(X:Any algebra):
    Realizes (X::e) (Γ.map (fun a=>a.ren (·+1))) σ:=by
  intro i B hi
  rw [List.getElem?_map] at hi
  cases he:Γ[i]? with
  | none=>simp [he] at hi
  | some a=>
    simp [he] at hi
    subst B
    obtain ⟨P,d,hP⟩:=h i a he
    exact ⟨P,d.weak X,hP⟩

theorem convDenote {g:Nat}{Δ:List Kind}{k:Kind}{a b:Ty}
    (h:Conversion g Δ k a b)(e:Env)(he:kindEnv e=Δ)(S:KindCarrier Candidate k):
    Denote algebra e a ⟨k,S⟩↔Denote algebra e b ⟨k,S⟩:=by
  induction h with
  | refl=>exact Iff.rfl
  | edge step ha hb=>
    exact ⟨fun p=>p.step step,fun p=>Denote.stepBack step (he ▸ ha.kinded) p⟩
  | symm _ ih=>exact ih.symm
  | trans _ _ ih jh=>exact ih.trans jh

/-- Intrinsic logical relation for every finite kind of the existing
pure formation derivation. All terms are interpreted equationally;
type erasure does not rely on selected reduction. -/
theorem fundamental {g:Nat}{Δ:List Kind}{Γ:List Ty}{t:Term}{A:Ty}
    (h:GTyped g Δ Γ t A)(pure:Pure t)(hc:ContextOK g Δ)
    (e:Env)(he:kindEnv e=Δ)(σ:Nat→Ty)(hσ:Realizes e Γ σ)
    (P:Candidate)(d:Denote algebra e A ⟨.star,P⟩):
    P.holds ((erase t).sub σ):=by
  induction h generalizing e σ P with
  | var h ha=>
    obtain ⟨Q,dq,hq⟩:=hσ _ _ h
    have de:=d.unique dq
    cases de
    exact hq
  | lam ha hb ih=>
    rename_i Δ Γ a b m
    cases pure with | lam hp=>
      cases d with | arr da db=>
        intro x hx
        have out:=ih hp hc e he (consSub x σ) (realizesCons hσ da hx) _ db
        have ee : TyEq ((erase m).sub (consSub x σ)) (.app (.lam .star ((erase m).sub (Ty.upSub σ))) x) := by
          rw [←betaSub]
          exact .symm (.edge (.beta _ _ _))
        exact Candidate.saturated _ ee out
  | app hf ha ihf iha=>
    cases pure with | app pf pa=>
      obtain ⟨Q,dq⟩:=Denote.total (L:=algebra) (ha.result hc).kinded he
      exact ihf pf hc e he σ hσ (arrow Q P) (.arr dq d) _ (iha pa hc e he σ hσ Q dq)
  | gen hk hb ih=>
    cases pure with | gen hp=>
      cases d with | all db=>
        intro X
        exact ih hp (hc.cons hk) (⟨_,X⟩::e) (by change _ :: kindEnv e = _ :: _;rw [he]) σ (realizesWeak hσ _) _ (db X)
  | spec hf ha ih=>
    cases pure with | spec hp=>
      obtain ⟨F,df⟩:=Denote.total (L:=algebra) (hf.result hc).kinded he
      obtain ⟨X,dx⟩:=Denote.total (L:=algebra) ha.kinded he
      cases df with | all db=>
        have rd:=(db X).plug dx
        have eq:=d.unique rd
        cases eq
        exact ih hp hc e he σ hσ _ (.all db) X
  | ask _ _=>cases pure
  | conv hf cv ih=>
    exact ih pure hc e he σ hσ P ((convDenote cv e he P).mpr d)

#print axioms betaSub
#print axioms convDenote
#print axioms fundamental
end NativeLongAsk.EquationalOrders
