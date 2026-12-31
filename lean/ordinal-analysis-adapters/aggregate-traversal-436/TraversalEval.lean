import OrderTraversalShape
import OrdinalAnalysisAdaptersAggregate436.ErasedRuntime

/-! The already independently specified pure closure evaluator, related
by exact erased beta reduction to the auxiliary typed traversal. No
order or rank semantics enters this simulation. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure OrderTraversalShape

def envAssign (vs : List Shape) (i : Nat) : Shape := (vs[i]?).getD (shape (OrderTraversal.leaf 0))
def applyBeta (f a : Shape) : Shape := match f with
  | .lam b => S.plug b a
  | _ => .lam (.var 0)

mutual
def realize : SValue → Shape
  | .closure b e => .lam (b.sub (Shape.upSub (envAssign (realizeEnv e))))
  | .poly b e => .gen (b.sub (envAssign (realizeEnv e)))
  | .zero => shape (OrderTraversal.leaf 0)
  | .one => shape (OrderTraversal.leaf 1)
  | .plus => shape (OrderTraversal.binary 2)
  | .plusLeft a => applyBeta (shape (OrderTraversal.binary 2)) (realize a)
  | .times => shape (OrderTraversal.binary 3)
  | .timesLeft a => applyBeta (shape (OrderTraversal.binary 3)) (realize a)
  | .power => shape OrderTraversal.power
  | .sum => shape OrderTraversal.indexed
  | .add a b => applyBeta (applyBeta (shape (OrderTraversal.binary 2)) (realize a)) (realize b)
  | .product a b => applyBeta (applyBeta (shape (OrderTraversal.binary 3)) (realize a)) (realize b)
  | .exp a => applyBeta (shape OrderTraversal.power) (realize a)
  | .indexed f => applyBeta (shape OrderTraversal.indexed) (realize f)
def realizeEnv : List SValue → List Shape
  | [] => []
  | a::e => realize a :: realizeEnv e
end

theorem envAssignCons (v : Shape) (e : List Shape) :
    envAssign (v::e)=fun | 0=>v | i+1=>envAssign e i := by funext i; cases i <;> rfl

theorem envLookup (e : List SValue) (i : Nat) : (realizeEnv e)[i]?=e[i]?.map realize := by
  induction e generalizing i with
  | nil => cases i <;> rfl
  | cons a e ih => cases i with | zero=>rfl | succ i=>exact ih i

theorem realizeValue (v : SValue) : S.Value (realize v) := by
  cases v <;> first | exact S.Value.lam _ | exact S.Value.gen _

def realizeTask : STask → Shape
  | .eval t e => t.sub (envAssign (realizeEnv e))
  | .app f a => .app (realize f) (realize a)
  | .spec f => .spec (realize f)

/-- Each successful ordinary evaluation is realized by the exact
call-by-value silent source semantics, including private type steps. -/
theorem SRun.traversalEval {q : STask} {v : SValue} (h : SRun q v) :
    S.Silent (realizeTask q) (realize v) := by
  induction h with
  | var h =>
    apply (show S.Silent _ _ from .refl (realize _)) |> Eq.mp ?_
    congr 1
    simp [realizeTask,Shape.sub,envAssign,envLookup,h]
  | lam => exact .refl _
  | gen => exact .refl _
  | app hf ha hc iff ia ic =>
    rename_i f a e p q v
    exact (iff.appL _).trans ((ia.appR (realizeValue p)).trans ic)
  | spec hf hc iff ic => exact iff.spec.trans ic
  | closure h ih =>
    rename_i b e a v
    have eq : S.plug (b.sub (Shape.upSub (envAssign (realizeEnv e)))) (realize a) =
        realizeTask (.eval b (a::e)) := by
      rw [S.betaSub]
      unfold realizeTask
      apply congrArg (fun f=>b.sub f)
      funext i; cases i <;> rfl
    exact .next (.beta (realizeValue a)) (eq.symm ▸ ih)
  | plus a => exact .next (.beta (realizeValue a)) (.refl _)
  | plusLeft a b => exact .next (.beta (realizeValue b)) (.refl _)
  | times a => exact .next (.beta (realizeValue a)) (.refl _)
  | timesLeft a b => exact .next (.beta (realizeValue b)) (.refl _)
  | power a => exact .next (.beta (realizeValue a)) (.refl _)
  | sum f => exact .next (.beta (realizeValue f)) (.refl _)
  | poly h ih => exact .next (.typeBeta _) ih

/-- Actual raw traversal root: closing the opaque order variable changes
only annotations, and primitive substitution is the exact same list of
independent primitive realizers used by the erased evaluator. -/
theorem closeOrderShape (t : Term) :
    shape (OrderTraversal.closeOrder t) = realizeTask (.eval (shape t) (eraseEnv primitiveEnv)) := by
  unfold OrderTraversal.closeOrder realizeTask
  rw [shapeSub,shapeTySub]
  congr 1
  funext i
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  rcases i with _|i
  · rfl
  · rfl

theorem pureEvalTraversal {t : Term} {v : Value} (h : Eval t primitiveEnv v) :
    ∃ u : Term, NativeLazyReceipt.Silent (OrderTraversal.closeOrder t) u ∧
      shape u=realize (eraseVal v) := by
  exact S.liftSilent h.erases.traversalEval _ (closeOrderShape _)

#print axioms SRun.traversalEval
#print axioms closeOrderShape
#print axioms pureEvalTraversal
end NativeLongAsk.OrderSemantic
