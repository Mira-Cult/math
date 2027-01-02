import OrdinalAnalysisAdaptersAggregate436.EquationalAggregate
import OrdinalAnalysisAdaptersAggregate436.OpenAggregateAddress
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk OrderSemantic OrderFormation OrderSemantic.OpenAggregate

/-- Quotation is a relation because the legacy opaque marker is a
distinguished ordinary value shape. Only this comparison module refers
to the old evaluator. The independent order upper imports none of it
as an interpretation theorem. -/
inductive Quote : OrderSemantic.Value→Ty→Prop where
  | closure {b env}(σ:Nat→Ty)(h:∀ i v,env[i]?=some v→Quote v (σ i)):
      Quote (.closure b env) (.lam .star ((erase b).sub (Ty.upSub σ)))
  | poly {b env}(σ:Nat→Ty)(h:∀ i v,env[i]?=some v→Quote v (σ i)):
      Quote (.poly b env) ((erase b).sub σ)
  | zero : Quote .zero zero
  | one : Quote .one one
  | plus : Quote .plus (binaryPrim 2)
  | plusLeft {a x}:Quote a x→Quote (.plusLeft a) (.app (binaryPrim 2) x)
  | times : Quote .times (binaryPrim 3)
  | timesLeft {a x}:Quote a x→Quote (.timesLeft a) (.app (binaryPrim 3) x)
  | power : Quote .power (unaryPrim 4)
  | sum : Quote .sum (unaryPrim 5)
  | add {a b x y}:Quote a x→Quote b y→Quote (.add a b) (plus x y)
  | product {a b x y}:Quote a x→Quote b y→Quote (.product a b) (product x y)
  | exp {a x}:Quote a x→Quote (.exp a) (power x)
  | indexed {f x}:Quote f x→Quote (.indexed f) (indexedSum x)
  | atom : Quote marker (param 0)

def QuoteEnv (env:List OrderSemantic.Value)(σ:Nat→Ty):Prop:=
  ∀ i v,env[i]?=some v→Quote v (σ i)

theorem quoteCons {env:List OrderSemantic.Value}{σ:Nat→Ty}{a:OrderSemantic.Value}{x:Ty}(h:QuoteEnv env σ)(ha:Quote a x):
    QuoteEnv (a::env) (consSub x σ):=by
  intro i v hv
  cases i with
  | zero=>simp at hv;subst v;exact ha
  | succ i=>exact h i v hv

inductive TaskQuote : Task→Ty→Prop where
  | eval {t env σ}:QuoteEnv env σ→TaskQuote (.eval t env) ((erase t).sub σ)
  | app {f a x y}:Quote f x→Quote a y→TaskQuote (.app f a) (.app x y)
  | spec {f x}:Quote f x→TaskQuote (.spec f) x

/-- Every finite old evaluation derivation respects the independent
formal beta equations. This is a comparison, not the upper proof. -/
theorem Run.quote {q:Task}{v:OrderSemantic.Value}(h:Run q v):
    ∀ e,TaskQuote q e→∃ t,Quote v t∧TyEq e t:=by
  induction h with
  | var hv=>
    intro e he;cases he with | eval h=>exact ⟨_,h _ _ hv,.refl _⟩
  | lam a b env=>
    intro e he;cases he with | eval h=>exact ⟨_,.closure _ h,.refl _⟩
  | gen k b env=>
    intro e he;cases he with | eval h=>exact ⟨_,.poly _ h,.refl _⟩
  | app hf ha hv iff ia iv=>
    intro e he;cases he with | eval h=>
      obtain ⟨u,qu,eu⟩:=iff _ (.eval h)
      obtain ⟨w,qw,ew⟩:=ia _ (.eval h)
      obtain ⟨z,qz,ez⟩:=iv _ (.app qu qw)
      exact ⟨z,qz,.trans (.trans (eqAppL eu _) (eqAppR ew _)) ez⟩
  | spec hf hv iff iv=>
    intro e he;cases he with | eval h=>
      obtain ⟨u,qu,eu⟩:=iff _ (.eval h)
      obtain ⟨z,qz,ez⟩:=iv _ (.spec qu)
      exact ⟨z,qz,.trans eu ez⟩
  | closure hb ih=>
    intro e he;cases he with | app hf ha=>
      cases hf with | closure σ hσ=>
        obtain ⟨u,qu,eu⟩:=ih _ (.eval (quoteCons hσ ha))
        refine ⟨u,qu,.trans ?_ eu⟩
        rw [←betaSub]
        exact .edge (.beta _ _ _)
  | plus a=>
    intro e he;cases he with | app hf ha=>
      cases hf;exact ⟨_,.plusLeft ha,.refl _⟩
  | plusLeft a b=>
    intro e he;cases he with | app hf hb=>
      cases hf with | plusLeft ha=>exact ⟨_,.add ha hb,binaryEq _ _ _⟩
  | times a=>
    intro e he;cases he with | app hf ha=>
      cases hf;exact ⟨_,.timesLeft ha,.refl _⟩
  | timesLeft a b=>
    intro e he;cases he with | app hf hb=>
      cases hf with | timesLeft ha=>exact ⟨_,.product ha hb,binaryEq _ _ _⟩
  | power a=>
    intro e he;cases he with | app hf ha=>
      cases hf;exact ⟨_,.exp ha,unaryEq _ _⟩
  | sum f=>
    intro e he;cases he with | app hf ha=>
      cases hf;exact ⟨_,.indexed ha,unaryEq _ _⟩
  | poly hb ih=>
    intro e he;cases he with | spec hf=>
      cases hf with | poly σ hσ=>exact ih _ (.eval hσ)

theorem quoteNumeral (n:Nat):Quote (OrderSemantic.numeral n) (num n):=by
  have h:Quote (OrderSemantic.numeral n) ((num n).sub Ty.var):=.poly _ (by simp)
  rwa [Ty.sub_id] at h

#print axioms Run.quote
#print axioms quoteNumeral
end NativeLongAsk.EquationalOrders
