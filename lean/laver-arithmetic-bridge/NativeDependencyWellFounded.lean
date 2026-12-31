import FiniteOrderAnalysis.HenkinReachability
import NativeHRootStock
import NativeRawForwardBridge

/-! Source-normalization transport for a different, independently
specified numerical order family. These hypotheses are local traversal
and constructor laws, not an assumed root well-order or rank bound. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
open scoped Classical
namespace NativeQuery.DependencyWellFounded
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open NativeLongAsk.FinitePlan.Numeric
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinReachability
noncomputable section
variable {B : Base}

theorem stepSeen (B : Base) : BinaryVisible B (CStep (B:=B)) :=
  fun h x y => (canonicalCompRelation B).stepWitness h x y

/-- Internally definable bad states cannot continue by any nonempty
finite path through the native typed computation. This follows by the
same candidate induction as actual reader normalization and allows
private administrative steps between two observed constructor calls. -/
theorem noBadReach (C : Nat) {t : Q B} (ht : CComp C t)
    {P : Q B → Prop} (visible : UnaryVisible B P)
    (progress : ∀ x, P x → ∃ y, StrictReach B CStep x y ∧ P y) : ¬ P t := by
  let Safe (x : Q B) := ∀ y, Reach B CStep x y → ¬ P y
  have seen : Predicate B Safe := by
    apply allQ
    have h := (root.next .nat).next .nat
    exact Form.arr (reachSeen (stepSeen B) h (Term.here B base).old (Term.here B _))
      (visible h (Term.here B _)).neg
  have hv (x : Q B) (hx : CValue x) (_hm : setMem B C x) : Safe x := by
    have no (z : Q B) (h : CStep x z) : False :=
      (canonicalCompRelation B).valueNoStep x z hx h
    intro y hy py
    rcases casesReach (stepSeen B) hy with rfl|⟨z,hz,_⟩
    · obtain ⟨_,⟨z,hz,_⟩,_⟩ := progress y py
      exact no _ hz
    · exact no _ hz
  have hs (x : Q B) (_h : ∃ z, CStep x z)
      (ih : ∀ z, CStep x z → Safe z) : Safe x := by
    intro y hy py
    rcases casesReach (stepSeen B) hy with rfl|⟨z,hz,hzy⟩
    · obtain ⟨a,⟨z,hz,hza⟩,pa⟩ := progress y py
      exact ih z hz a hza pa
    · exact ih z hz y hzy py
  exact relCompInduct (canonicalCompRelation B) C Safe seen hv hs t ht t (refl t)

/-- Exact interface for an independent constructor dependency system.
Each bad order has a bad child; the child call is a nonempty actual
native computation. All families are source-definable on numerical
codes in this same diagram. No global well-foundedness is an input. -/
structure Transport (B : Base) where
  order : Q B → Q B → Q B → Prop
  orderSeen : TernaryVisible B order
  child : Q B → Q B → Prop
  state : Q B → Q B → Prop
  stateSeen : BinaryVisible B state
  badChild : ∀ n, Bad B (order n) → ∃ m, child n m ∧ Bad B (order m)
  childRun : ∀ n m t, state n t → child n m →
    ∃ u, state m u ∧ StrictReach B CStep t u

def Transport.badState (T : Transport B) (t : Q B) : Prop :=
  ∃ n, T.state n t ∧ Bad B (T.order n)

theorem Transport.badStateSeen (T : Transport B) : UnaryVisible B T.badState := by
  intro Y a t h tt
  apply someQ
  exact Form.conj (T.stateSeen (h.next .nat) (Term.here B a) tt.old)
    (badVisible (R:=T.order) T.orderSeen (h.next .nat) (Term.here B a))

theorem Transport.progress (T : Transport B) :
    ∀ x, T.badState x → ∃ y, StrictReach B CStep x y ∧ T.badState y := by
  intro x ⟨n,hnt,hn⟩
  obtain ⟨m,hm,hbad⟩ := T.badChild n hn
  obtain ⟨y,hy,run⟩ := T.childRun n m x hnt hm
  exact ⟨y,run,m,hy,hbad⟩

theorem Transport.noBadAt (T : Transport B) (C : Nat) {t n : Q B}
    (h : CComp C t) (hn : T.state n t) : NoBad B (T.order n) := by
  intro bad
  exact noBadReach C h T.badStateSeen T.progress ⟨n,hn,bad⟩

/-- A fixed grade-admitted traversal root yields a literal Stock proof
of the supplied numerical comparator once its exact arbitrary-model
constructor/state representation is provided. The representation is
not allowed to supply well-foundedness. -/
theorem stockFromTraversal {k : Nat} (hk : 2 ≤ k) (t : NativeLongAsk.Term) (a : HType)
    (ht : HTyped k (fun _=>0) [] t a) (hs : tmScoped 0 0 t) (p : PR 2)
    (model : ∀ M : Henkin k, let B : Base := ⟨k,hk,M⟩; ∃ (T : Transport B) (n : Q B),
      T.state n (Aperture.PRA.lit (tmCode t)) ∧
      ∀ y x, FiniteOrderAnalysis.HenkinOrderProduct.below p y x → T.order n y x) :
    ∃ q : Pf, infer (Ctx.empty k) q=some ⟨[],[WO (formula p)]⟩ := by
  apply noBadStock hk p
  intro M
  let B : Base := ⟨k,hk,M⟩
  obtain ⟨T,n,hnt,compare⟩ := model M
  obtain ⟨C,hC⟩ := hRootRelated B t a ht hs
  exact NoBad.mono (T.noBadAt C hC hnt) compare

#print axioms noBadReach
#print axioms Transport.noBadAt
#print axioms stockFromTraversal
end
end NativeQuery.DependencyWellFounded
