import NativeLongAskSyntax
import OrdinalAnalysis.OperatorArithmetic

/-!
Actual pure operator evaluator with a distinguished fixed primitive
environment. The opaque constructors are order data. This evaluator
erases type annotations but preserves the suspension boundary of type
abstraction. There is no Ask rule.
-/
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis

inductive Value where
  | closure (body : Term) (env : List Value)
  | poly (body : Term) (env : List Value)
  | zero
  | one
  | plus
  | plusLeft (a : Value)
  | times
  | timesLeft (a : Value)
  | power
  | sum
  | add (a b : Value)
  | product (a b : Value)
  | exp (a : Value)
  | indexed (f : Value)
  deriving Repr

inductive Task where
  | eval (t : Term) (env : List Value)
  | app (f a : Value)
  | spec (f : Value)

inductive Run : Task → Value → Prop where
    | var {i env v} : env[i]? = some v → Run (.eval (.var i) env) v
    | lam (a : Ty) (body : Term) (env : List Value) :
        Run (.eval (.lam a body) env) (.closure body env)
    | gen (k : Kind) (body : Term) (env : List Value) :
        Run (.eval (.gen k body) env) (.poly body env)
    | app {f a env p q v} : Run (.eval f env) p → Run (.eval a env) q → Run (.app p q) v →
        Run (.eval (.app f a) env) v
    | spec {f a env p v} : Run (.eval f env) p → Run (.spec p) v → Run (.eval (.spec f a) env) v
    | closure {body env a v} : Run (.eval body (a::env)) v → Run (.app (.closure body env) a) v
    | plus (a : Value) : Run (.app .plus a) (.plusLeft a)
    | plusLeft (a b : Value) : Run (.app (.plusLeft a) b) (.add a b)
    | times (a : Value) : Run (.app .times a) (.timesLeft a)
    | timesLeft (a b : Value) : Run (.app (.timesLeft a) b) (.product a b)
    | power (a : Value) : Run (.app .power a) (.exp a)
    | sum (f : Value) : Run (.app .sum f) (.indexed f)
    | poly {body env v} : Run (.eval body env) v → Run (.spec (.poly body env)) v

abbrev Eval (t : Term) (e : List Value) (v : Value) := Run (.eval t e) v
abbrev Apply (f a v : Value) := Run (.app f a) v
abbrev Specialize (f v : Value) := Run (.spec f) v

/-- The actual primitive values correspond to the published fixed
ordinary operator context, in order. -/
def primitiveEnv : List Value := [.zero,.one,.plus,.times,.power,.sum]

def numeral (n : Nat) : Value :=
  .poly (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) (iterateBody n))) []

theorem numeralEval (n : Nat) : Eval (NativeLongAsk.numeral n) [] (numeral n) :=
  .gen _ _ _

/-- Actual order interpretation of ground constructor values.
No termination premise is hidden: indexed sums require a meaning
for the actual numerical application at every index. -/
inductive Meaning : Value → RelationalOrder.{0} → Prop where
  | zero : Meaning .zero (RelationalOrder.finite 0)
  | one : Meaning .one RelationalOrder.singleton
  | add {a b A B} : Meaning a A → Meaning b B →
      Meaning (.add a b) (RelationalOrder.addition A B)
  | product {a b A B} : Meaning a A → Meaning b B →
      Meaning (.product a b) (RelationalOrder.multiplication A B)
  | exp {a A} : Meaning a A → Meaning (.exp a) (RelationalOrder.exponentWords A)
  | indexed {f : Value} {A : Nat → RelationalOrder.{0}} {v : Nat → Value} :
      (∀ n, Apply f (numeral n) (v n)) → (∀ n, Meaning (v n) (A n)) →
      Meaning (.indexed f) (RelationalOrder.indexedSum RelationalOrder.natural (fun i=>A i.down))

theorem Meaning.wf {v : Value} {A : RelationalOrder.{0}} (h : Meaning v A) : WellFounded A.lt := by
  induction h with
  | zero => exact InvImage.wf (fun x : ULift (Fin 0)=>x.down.val) Nat.lt_wfRel.wf
  | one => exact RelationalOrder.singleton_wf
  | add _ _ ha hb => exact RelationalOrder.addition_wf ha hb
  | product _ _ ha hb => exact RelationalOrder.multiplication_wf ha hb
  | exp _ h => exact RelationalOrder.exponentWords_wf h
  | indexed _ _ ih =>
    exact RelationalOrder.indexedSum_wf RelationalOrder.natural_wf (fun i=>ih i.down)

theorem Run.unique {q : Task} {v w : Value} (h : Run q v) (h' : Run q w) : v=w := by
  induction h generalizing w with
  | var a =>
    cases h' with
    | var b => exact Option.some.inj (a.symm.trans b)
  | lam => cases h'; rfl
  | gen => cases h'; rfl
  | app hf ha hc iff ia ic =>
    cases h' with
    | app hf' ha' hc' =>
      have e := iff hf'
      have d := ia ha'
      subst_vars
      exact ic hc'
  | spec hf hc iff ic =>
    cases h' with
    | spec hf' hc' =>
      have e := iff hf'
      subst_vars
      exact ic hc'
  | closure hb ih =>
    cases h' with
    | closure hb' => exact ih hb'
  | plus => cases h'; rfl
  | plusLeft => cases h'; rfl
  | times => cases h'; rfl
  | timesLeft => cases h'; rfl
  | power => cases h'; rfl
  | sum => cases h'; rfl
  | poly hb ih =>
    cases h' with
    | poly hb' => exact ih hb'

theorem Meaning.unique {v : Value} {A B : RelationalOrder.{0}}
    (h : Meaning v A) (h' : Meaning v B) : A=B := by
  induction h generalizing B with
  | zero => cases h'; rfl
  | one => cases h'; rfl
  | add _ _ ha hb =>
    cases h' with
    | add ha' hb' => rw [ha ha',hb hb']
  | product _ _ ha hb =>
    cases h' with
    | product ha' hb' => rw [ha ha',hb hb']
  | exp _ ha =>
    cases h' with
    | exp ha' => rw [ha ha']
  | indexed hApp hMean ih =>
    cases h' with
    | indexed hApp' hMean' =>
      congr 1
      funext i
      have e := Run.unique (hApp i.down) (hApp' i.down)
      exact ih i.down (e.symm ▸ hMean' i.down)

#print axioms Run.unique
#print axioms Meaning.unique
#print axioms Meaning.wf
end NativeLongAsk.OrderSemantic
