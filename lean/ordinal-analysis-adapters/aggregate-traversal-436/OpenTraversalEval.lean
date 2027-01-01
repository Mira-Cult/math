import OrdinalAnalysisAdaptersAggregate436.OpenAggregateTraversal
import TraversalTags

/-! Coupled actual baseline, marked evaluator and erased traversal
semantics. Distinguish the designated atom in the coupled value type;
this avoids identifying it with an accidentally malformed constructor. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk NativeQuery.NativeAnnotationErasure OrderTraversalShape
abbrev EShape := NativeQuery.NativeAnnotationErasure.Shape

inductive MarkedValue where
  | closure (t : Term) (env : List MarkedValue)
  | poly (t : Term) (env : List MarkedValue)
  | zero | atom | one | plus
  | plusLeft (a : MarkedValue)
  | times
  | timesLeft (a : MarkedValue)
  | power | sum
  | add (a b : MarkedValue)
  | product (a b : MarkedValue)
  | exp (a : MarkedValue)
  | indexed (f : MarkedValue)

mutual
def MarkedValue.erase (input : Value) : MarkedValue→Value
  | .closure t e=>.closure t (MarkedValue.eraseEnv input e)
  | .poly t e=>.poly t (MarkedValue.eraseEnv input e)
  | .zero=>.zero | .atom=>input | .one=>.one | .plus=>.plus
  | .plusLeft a=>.plusLeft (a.erase input)
  | .times=>.times | .timesLeft a=>.timesLeft (a.erase input)
  | .power=>.power | .sum=>.sum
  | .add a b=>.add (a.erase input) (b.erase input)
  | .product a b=>.product (a.erase input) (b.erase input)
  | .exp a=>.exp (a.erase input)
  | .indexed f=>.indexed (f.erase input)
def MarkedValue.eraseEnv (input : Value) : List MarkedValue→List Value
  | []=>[]
  | a::e=>a.erase input::eraseEnv input e
end

mutual
def MarkedValue.realize : MarkedValue→EShape
  | .closure b e=>.lam ((shape b).sub (NativeQuery.NativeAnnotationErasure.Shape.upSub (envAssign (MarkedValue.realizeEnv e))))
  | .poly b e=>.gen ((shape b).sub (envAssign (MarkedValue.realizeEnv e)))
  | .zero=>shape (OrderTraversal.leaf 0)
  | .atom=>shape (OrderTraversal.leaf 6)
  | .one=>shape (OrderTraversal.leaf 1)
  | .plus=>shape (OrderTraversal.binary 2)
  | .plusLeft a=>applyBeta (shape (OrderTraversal.binary 2)) a.realize
  | .times=>shape (OrderTraversal.binary 3)
  | .timesLeft a=>applyBeta (shape (OrderTraversal.binary 3)) a.realize
  | .power=>shape OrderTraversal.power
  | .sum=>shape OrderTraversal.indexed
  | .add a b=>applyBeta (applyBeta (shape (OrderTraversal.binary 2)) a.realize) b.realize
  | .product a b=>applyBeta (applyBeta (shape (OrderTraversal.binary 3)) a.realize) b.realize
  | .exp a=>applyBeta (shape OrderTraversal.power) a.realize
  | .indexed f=>applyBeta (shape OrderTraversal.indexed) f.realize
def MarkedValue.realizeEnv : List MarkedValue→List EShape
  | []=>[]
  | a::e=>a.realize::realizeEnv e
end

theorem MarkedValue.realizeValue (v : MarkedValue) : S.Value v.realize := by
  cases v <;> first | exact S.Value.lam _ | exact S.Value.gen _

theorem MarkedValue.eraseLookup (input : Value) (e : List MarkedValue) (i : Nat) :
    (eraseEnv input e)[i]?=e[i]?.map (erase input) := by
  induction e generalizing i with
  | nil=>cases i <;> rfl
  | cons a e ih=>cases i with | zero=>rfl | succ i=>exact ih i

theorem MarkedValue.realizeLookup (e : List MarkedValue) (i : Nat) :
    (realizeEnv e)[i]?=e[i]?.map realize := by
  induction e generalizing i with
  | nil=>cases i <;> rfl
  | cons a e ih=>cases i with | zero=>rfl | succ i=>exact ih i

mutual
def MarkedValue.ofValue : Value→MarkedValue
  | .closure t e=>.closure t (MarkedValue.ofEnv e)
  | .poly t e=>.poly t (MarkedValue.ofEnv e)
  | .zero=>.zero | .one=>.one | .plus=>.plus
  | .plusLeft a=>.plusLeft (ofValue a)
  | .times=>.times | .timesLeft a=>.timesLeft (ofValue a)
  | .power=>.power | .sum=>.sum
  | .add a b=>.add (ofValue a) (ofValue b)
  | .product a b=>.product (ofValue a) (ofValue b)
  | .exp a=>.exp (ofValue a)
  | .indexed f=>.indexed (ofValue f)
def MarkedValue.ofEnv : List Value→List MarkedValue
  | []=>[]
  | a::e=>ofValue a::ofEnv e
end

mutual
theorem MarkedValue.eraseOfValue (input : Value) (v : Value) : (ofValue v).erase input=v := by
  cases v <;> simp [ofValue,erase,eraseOfValue,eraseOfEnv]
theorem MarkedValue.eraseOfEnv (input : Value) (e : List Value) : eraseEnv input (ofEnv e)=e := by
  cases e <;> simp [ofEnv,eraseEnv,eraseOfValue,eraseOfEnv]
end

mutual
theorem MarkedValue.realizeOfValue (v : Value) : (ofValue v).realize=OrderSemantic.realize (eraseVal v) := by
  cases v <;> simp [ofValue,MarkedValue.realize,OrderSemantic.realize,eraseVal,realizeOfValue,realizeOfEnv]
theorem MarkedValue.realizeOfEnv (e : List Value) :
    MarkedValue.realizeEnv (ofEnv e)=OrderSemantic.realizeEnv (OrderSemantic.eraseEnv e) := by
  cases e <;> simp [ofEnv,MarkedValue.realizeEnv,OrderSemantic.realizeEnv,OrderSemantic.eraseEnv,realizeOfValue,realizeOfEnv]
end

inductive MarkedTask where
  | eval (t : Term) (e : List MarkedValue)
  | app (f a : MarkedValue)
  | spec (f : MarkedValue)

def MarkedTask.erase (input : Value) : MarkedTask→Task
  | .eval t e=>.eval t (MarkedValue.eraseEnv input e)
  | .app f a=>.app (f.erase input) (a.erase input)
  | .spec f=>.spec (f.erase input)

def MarkedTask.realize : MarkedTask→EShape
  | .eval t e=>(shape t).sub (envAssign (MarkedValue.realizeEnv e))
  | .app f a=>.app f.realize a.realize
  | .spec f=>.spec f.realize

/-- The actual baseline evaluator transports the distinguished atom
into the second runtime and the actual selected traversal simultaneously.
There is no evaluation rule for a marked atom. -/
theorem Run.markedEval {q : Task} {v : Value} (h : Run q v) (p : MarkedTask)
    (hp : p.erase .zero=q) :
    ∃ w : MarkedValue,w.erase .zero=v ∧ Run (p.erase marker) (w.erase marker) ∧
      S.Silent p.realize w.realize := by
  induction h generalizing p with
  | var h=>
    rename_i i e₀ v
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i t e
    obtain ⟨rfl,rfl⟩:=hp
    rw [MarkedValue.eraseLookup] at h
    cases he : e[i]? with
    | none=>simp [he] at h
    | some w=>
      simp [he] at h
      refine ⟨w,h,.var ?_,?_⟩
      · rw [MarkedValue.eraseLookup,he];rfl
      · have e' : (MarkedTask.eval (.var i) e).realize=w.realize := by
          simp [MarkedTask.realize,shape,NativeQuery.NativeAnnotationErasure.Shape.sub,envAssign,MarkedValue.realizeLookup,he]
        rw [e']
        exact .refl _
  | lam a b e=>
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i t env
    obtain ⟨rfl,rfl⟩:=hp
    exact ⟨.closure b env,rfl,.lam _ _ _,.refl _⟩
  | gen k b e=>
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i t env
    obtain ⟨rfl,rfl⟩:=hp
    exact ⟨.poly b env,rfl,.gen _ _ _,.refl _⟩
  | app hf ha hc iff ia ic =>
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i t env
    obtain ⟨rfl,rfl⟩:=hp
    obtain ⟨f,hf',hrf,hsf⟩:=iff (.eval _ env) rfl
    obtain ⟨a,ha',hra,hsa⟩:=ia (.eval _ env) rfl
    obtain ⟨w,hw,hrw,hsw⟩:=ic (.app f a) (by simp [MarkedTask.erase,hf',ha'])
    exact ⟨w,hw,.app hrf hra hrw,(hsf.appL _).trans ((hsa.appR f.realizeValue).trans hsw)⟩
  | spec hf hc iff ic =>
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i t env
    obtain ⟨rfl,rfl⟩:=hp
    obtain ⟨f,hf',hrf,hsf⟩:=iff (.eval _ env) rfl
    obtain ⟨w,hw,hrw,hsw⟩:=ic (.spec f) (by simp [MarkedTask.erase,hf'])
    exact ⟨w,hw,.spec hrf hrw,hsf.spec.trans hsw⟩
  | closure hb ih=>
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i f a
    obtain ⟨hf,ha⟩:=hp
    cases f <;> simp [MarkedValue.erase] at hf
    rename_i b env
    obtain ⟨rfl,rfl⟩:=hf
    subst_vars
    obtain ⟨w,hw,hrw,hsw⟩:=ih (.eval b (a::env)) rfl
    have e : S.plug ((shape b).sub (NativeQuery.NativeAnnotationErasure.Shape.upSub (envAssign (MarkedValue.realizeEnv env)))) a.realize =
        (MarkedTask.eval b (a::env)).realize := by
      rw [S.betaSub]
      unfold MarkedTask.realize
      apply congrArg (fun f=>(shape b).sub f)
      funext i;cases i <;> rfl
    exact ⟨w,hw,.closure hrw,.next (.beta a.realizeValue) (e.symm ▸ hsw)⟩
  | plus a=>
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i f b
    obtain ⟨hf,ha⟩:=hp
    cases f <;> simp [MarkedValue.erase] at hf
    subst a
    exact ⟨.plusLeft b,rfl,.plus _,.next (.beta b.realizeValue) (.refl _)⟩
  | plusLeft a b=>
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i f c
    obtain ⟨hf,hc⟩:=hp
    cases f <;> simp [MarkedValue.erase] at hf
    rename_i a'
    subst a;subst b
    exact ⟨.add a' c,rfl,.plusLeft _ _,.next (.beta c.realizeValue) (.refl _)⟩
  | times a=>
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i f b
    obtain ⟨hf,ha⟩:=hp
    cases f <;> simp [MarkedValue.erase] at hf
    subst a
    exact ⟨.timesLeft b,rfl,.times _,.next (.beta b.realizeValue) (.refl _)⟩
  | timesLeft a b=>
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i f c
    obtain ⟨hf,hc⟩:=hp
    cases f <;> simp [MarkedValue.erase] at hf
    rename_i a'
    subst a;subst b
    exact ⟨.product a' c,rfl,.timesLeft _ _,.next (.beta c.realizeValue) (.refl _)⟩
  | power a=>
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i f b
    obtain ⟨hf,ha⟩:=hp
    cases f <;> simp [MarkedValue.erase] at hf
    subst a
    exact ⟨.exp b,rfl,.power _,.next (.beta b.realizeValue) (.refl _)⟩
  | sum a=>
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i f b
    obtain ⟨hf,ha⟩:=hp
    cases f <;> simp [MarkedValue.erase] at hf
    subst a
    exact ⟨.indexed b,rfl,.sum _,.next (.beta b.realizeValue) (.refl _)⟩
  | poly hb ih=>
    cases p <;> simp [MarkedTask.erase] at hp
    rename_i f
    cases f <;> simp [MarkedValue.erase] at hp
    rename_i b e
    obtain ⟨rfl,rfl⟩:=hp
    obtain ⟨w,hw,hrw,hsw⟩:=ih (.eval b e) rfl
    exact ⟨w,hw,.poly hrw,.next (.typeBeta _) hsw⟩

#print axioms Run.markedEval
end NativeLongAsk.OrderSemantic.OpenAggregate
