import TraversalTags
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure OrderTraversalShape

/-- Exact raw selected run, retaining source terms and observed replies. -/
inductive NativeReplyRun : Term → List Nat → Term → Prop where
  | silent {a b} : NativeLazyReceipt.Silent a b → NativeReplyRun a [] b
  | step {a b c d n ns} : NativeLazyReceipt.Silent a b → Selected b (some n) c →
      NativeReplyRun c ns d → NativeReplyRun a (n::ns) d

theorem ReplyRun.native {a b ns} (h : ReplyRun a ns b) :
    ∀ t : Term, shape t=a → ∃ u, NativeReplyRun t ns u ∧ shape u=b := by
  induction h with
  | silent h =>
    intro t e
    obtain ⟨u,hu,e'⟩ := S.liftSilent h t e
    exact ⟨u,.silent hu,e'⟩
  | step h r k ih =>
    intro t e
    obtain ⟨u,hu,e'⟩ := S.liftSilent h t e
    obtain ⟨v,hv,e''⟩ := S.liftStep r u e'
    obtain ⟨w,hw,ew⟩ := ih v e''
    exact ⟨w,.step hu hv hw,ew⟩

/-- Every ground constructor in the independent evaluator can be
observed by the indicated tag, and this observation terminates at the
actual Church numeral. -/
inductive ConstructorOf : SValue → Nat → List Nat → Prop where
  | zero : ConstructorOf .zero 0 []
  | one : ConstructorOf .one 1 []
  | add a b : ConstructorOf (.add a b) 2 [0]
  | product a b : ConstructorOf (.product a b) 3 [0]
  | exp a : ConstructorOf (.exp a) 4 [0]
  | indexed f : ConstructorOf (.indexed f) 5 [0]

theorem ConstructorOf.observed {v tag ns} (h : ConstructorOf v tag ns) :
    ReplyRun (.app (realize v) (S.num 0)) ns (S.num tag) := by
  cases h with
  | zero | one =>
    apply ReplyRun.silent
    apply S.Silent.next (.beta (numValue 0))
    exact .refl _
  | add a b =>
    rw [realize,binaryShape _ _ _ (realizeClosed a) (realizeClosed b)]
    exact probeTag _ _ (binaryChildClosed _ _ (realizeClosed a) (realizeClosed b)) (.lam _)
  | product a b =>
    rw [realize,binaryShape _ _ _ (realizeClosed a) (realizeClosed b)]
    exact probeTag _ _ (binaryChildClosed _ _ (realizeClosed a) (realizeClosed b)) (.lam _)
  | exp a =>
    rw [realize,powerShape _ (realizeClosed a)]
    exact probeTag _ _ (realizeClosed a) (realizeValue a)
  | indexed f =>
    rw [realize,indexedShape _ (realizeClosed f)]
    exact probeTag _ _ (indexedChildClosed _ (realizeClosed f)) (.lam _)

inductive ChildOf : SValue → List Nat → SValue → Prop where
  | addLeft a b : ChildOf (.add a b) [1,0] a
  | addRight a b : ChildOf (.add a b) [1,1] b
  | productLeft a b : ChildOf (.product a b) [1,0] a
  | productRight a b : ChildOf (.product a b) [1,1] b
  | exp a : ChildOf (.exp a) [1] a
  | indexed f n v : SRun (.app f (eraseVal (OrderSemantic.numeral n))) v →
      ChildOf (.indexed f) [1,n] v

theorem ChildOf.observed {v ns w} (h : ChildOf v ns w) :
    ReplyRun (.app (realize v) (S.num 0)) ns (.app (realize w) (S.num 0)) := by
  cases h with
  | addLeft => exact binaryRun 2 0 _ _
  | addRight => exact binaryRun 2 1 _ _
  | productLeft => exact binaryRun 3 0 _ _
  | productRight => exact binaryRun 3 1 _ _
  | exp =>
    rw [realize,powerShape _ (realizeClosed _)]
    exact probeChoice 4 _ (realizeClosed _) (realizeValue _) 1
  | indexed f n v h => exact indexedRun n h

#print axioms ReplyRun.native
#print axioms ConstructorOf.observed
#print axioms ChildOf.observed
end NativeLongAsk.OrderSemantic
