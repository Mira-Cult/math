import OrdinalAnalysisAdaptersAggregate436.CPSErasure
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure

/-- Exact finite erased values: annotations are omitted, but type
abstraction/application and every closure environment are retained. -/
inductive SValue where
  | closure (body : Shape) (env : List SValue)
  | poly (body : Shape) (env : List SValue)
  | zero | one | plus
  | plusLeft (a : SValue)
  | times
  | timesLeft (a : SValue)
  | power | sum
  | add (a b : SValue)
  | product (a b : SValue)
  | exp (a : SValue)
  | indexed (f : SValue)
  deriving Repr

mutual
def eraseVal : Value → SValue
  | .closure b e => .closure (shape b) (eraseEnv e)
  | .poly b e => .poly (shape b) (eraseEnv e)
  | .zero=>.zero | .one=>.one | .plus=>.plus
  | .plusLeft a=>.plusLeft (eraseVal a)
  | .times=>.times | .timesLeft a=>.timesLeft (eraseVal a)
  | .power=>.power | .sum=>.sum
  | .add a b=>.add (eraseVal a) (eraseVal b)
  | .product a b=>.product (eraseVal a) (eraseVal b)
  | .exp a=>.exp (eraseVal a)
  | .indexed f=>.indexed (eraseVal f)
def eraseEnv : List Value → List SValue
  | []=>[]
  | a::e=>eraseVal a :: eraseEnv e
end

mutual
def quoteVal : SValue → Value
  | .closure b e => .closure (quoteShape b) (quoteEnv e)
  | .poly b e => .poly (quoteShape b) (quoteEnv e)
  | .zero=>.zero | .one=>.one | .plus=>.plus
  | .plusLeft a=>.plusLeft (quoteVal a)
  | .times=>.times | .timesLeft a=>.timesLeft (quoteVal a)
  | .power=>.power | .sum=>.sum
  | .add a b=>.add (quoteVal a) (quoteVal b)
  | .product a b=>.product (quoteVal a) (quoteVal b)
  | .exp a=>.exp (quoteVal a)
  | .indexed f=>.indexed (quoteVal f)
def quoteEnv : List SValue → List Value
  | []=>[]
  | a::e=>quoteVal a :: quoteEnv e
end

mutual
theorem eraseQuoteVal (v : SValue) : eraseVal (quoteVal v)=v := by
  cases v <;> simp [eraseVal,quoteVal,shapeQuote,eraseQuoteVal,eraseQuoteEnv]
theorem eraseQuoteEnv (e : List SValue) : eraseEnv (quoteEnv e)=e := by
  cases e <;> simp [eraseEnv,quoteEnv,eraseQuoteVal,eraseQuoteEnv]
end

theorem lookupEraseEnv (e : List Value) (i : Nat) :
    (eraseEnv e)[i]?=e[i]?.map eraseVal := by
  induction e generalizing i with
  | nil => cases i <;> rfl
  | cons a e ih =>cases i with | zero=>rfl | succ i=>exact ih i

inductive STask where
  | eval (t : Shape) (env : List SValue)
  | app (f a : SValue)
  | spec (f : SValue)
  deriving Repr

def eraseTask : Task → STask
  | .eval t e=>.eval (shape t) (eraseEnv e)
  | .app f a=>.app (eraseVal f) (eraseVal a)
  | .spec f=>.spec (eraseVal f)

def quoteTask : STask → Task
  | .eval t e=>.eval (quoteShape t) (quoteEnv e)
  | .app f a=>.app (quoteVal f) (quoteVal a)
  | .spec f=>.spec (quoteVal f)

theorem eraseQuoteTask (q : STask) : eraseTask (quoteTask q)=q := by
  cases q <;> simp [eraseTask,quoteTask,shapeQuote,eraseQuoteVal,eraseQuoteEnv]

inductive SRun : STask → SValue → Prop where
  | var {i e v} : e[i]?=some v → SRun (.eval (.var i) e) v
  | lam (b : Shape) (e : List SValue) : SRun (.eval (.lam b) e) (.closure b e)
  | gen (b : Shape) (e : List SValue) : SRun (.eval (.gen b) e) (.poly b e)
  | app {f a e p q v} : SRun (.eval f e) p → SRun (.eval a e) q → SRun (.app p q) v → SRun (.eval (.app f a) e) v
  | spec {f e p v} : SRun (.eval f e) p → SRun (.spec p) v → SRun (.eval (.spec f) e) v
  | closure {b e a v} : SRun (.eval b (a::e)) v → SRun (.app (.closure b e) a) v
  | plus (a : SValue) : SRun (.app .plus a) (.plusLeft a)
  | plusLeft (a b : SValue) : SRun (.app (.plusLeft a) b) (.add a b)
  | times (a : SValue) : SRun (.app .times a) (.timesLeft a)
  | timesLeft (a b : SValue) : SRun (.app (.timesLeft a) b) (.product a b)
  | power (a : SValue) : SRun (.app .power a) (.exp a)
  | sum (f : SValue) : SRun (.app .sum f) (.indexed f)
  | poly {b e v} : SRun (.eval b e) v → SRun (.spec (.poly b e)) v

theorem Run.erases {q : Task} {v : Value} (h : Run q v) : SRun (eraseTask q) (eraseVal v) := by
  induction h with
  | var h => apply SRun.var; rw [lookupEraseEnv,h]; rfl
  | lam => exact .lam _ _
  | gen => exact .gen _ _
  | app _ _ _ hf ha hc => exact .app hf ha hc
  | spec _ _ hf hc => exact .spec hf hc
  | closure _ h => exact .closure h
  | plus => exact .plus _
  | plusLeft => exact .plusLeft _ _
  | times => exact .times _
  | timesLeft => exact .timesLeft _ _
  | power => exact .power _
  | sum => exact .sum _
  | poly _ h => exact .poly h

theorem lookupQuoteEnv (e : List SValue) (i : Nat) :
    (quoteEnv e)[i]?=e[i]?.map quoteVal := by
  induction e generalizing i with
  | nil=>cases i <;> rfl
  | cons a e ih=>cases i with | zero=>rfl | succ i=>exact ih i

theorem SRun.quotes {q : STask} {v : SValue} (h : SRun q v) : Run (quoteTask q) (quoteVal v) := by
  induction h with
  | var h=>apply Run.var; rw [lookupQuoteEnv,h]; rfl
  | lam=>exact .lam _ _ _
  | gen=>exact .gen _ _ _
  | app _ _ _ hf ha hc=>exact .app hf ha hc
  | spec _ _ hf hc=>exact .spec hf hc
  | closure _ h=>exact .closure h
  | plus=>exact .plus _
  | plusLeft=>exact .plusLeft _ _
  | times=>exact .times _
  | timesLeft=>exact .timesLeft _ _
  | power=>exact .power _
  | sum=>exact .sum _
  | poly _ h=>exact .poly h

theorem SRun.unique {q : STask} {v w : SValue} (h : SRun q v) (h' : SRun q w) : v=w := by
  have e := Run.unique h.quotes h'.quotes
  have e' := congrArg eraseVal e
  simpa [eraseQuoteVal] using e'
#print axioms Run.erases
#print axioms SRun.quotes
#print axioms SRun.unique
end NativeLongAsk.OrderSemantic