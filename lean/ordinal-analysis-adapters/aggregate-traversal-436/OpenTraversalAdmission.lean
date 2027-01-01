import OpenTraversalCoordinates
import OrdinalAnalysisAdaptersAggregate436.OpenAggregatePrefix
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk NativeLazyReceipt NativeQuery.RawSourceOrder
open NativeLongAsk.ReceiptProofPlan.Numeric
open TraversalPathHost TraversalPath
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.MarkerAddress

def TagAt (q tag : Nat) : Prop :=
  ∃ o,test openCanonicalTag o q=1 ∧ (decode o).1=tag

def ChildAt (q arity index u : Nat) : Prop :=
  ∃ p,test canonicalChild p (childKey q arity index)=1 ∧ test (checkStatusPR sourceI) p q-1=u

theorem tagAtActual {t : Term} {m : MarkedValue} {s : Shape}
    (ht : MarkedRealizes t m) (hs : ShapeTraversal s m) : TagAt (code t) s.tag := by
  obtain ⟨o,ho⟩:=markedCanonicalTagExists ht hs
  exact ⟨o,ho,markedCanonicalTagCorrect ht hs ho⟩

theorem tagAtExact {t : Term} {m : MarkedValue} {s : Shape} {tag : Nat}
    (ht : MarkedRealizes t m) (hs : ShapeTraversal s m) (h : TagAt (code t) tag) :
    tag=s.tag := by
  obtain ⟨o,ho,he⟩:=h
  exact he.symm.trans (markedCanonicalTagCorrect ht hs ho)

theorem childAtActual {t : Term} {m : MarkedValue} {s a : Shape} {n : Nat}
    (ht : MarkedRealizes t m) (hs : ShapeTraversal s m) (hc : ShapeChild s n a) :
    ∃ q,ChildAt (code t) s.childArity n q := by
  obtain ⟨p,hp⟩:=markedCanonicalChildExists ht hs hc
  exact ⟨_,p,hp,rfl⟩

theorem childAtExact {t : Term} {m : MarkedValue} {s a : Shape} {n q : Nat}
    (ht : MarkedRealizes t m) (hs : ShapeTraversal s m) (hc : ShapeChild s n a)
    (h : ChildAt (code t) s.childArity n q) :
    ∃ u w,code u=q ∧ ShapeTraversal a w ∧ MarkedRealizes u w := by
  obtain ⟨p,hp,hq⟩:=h
  obtain ⟨u,path,w,ep,_,hr,hw,he⟩:=markedCanonicalChildCorrect ht hs hc hp
  refine ⟨u,w,?_,hw,he⟩
  rw [←ep,checkStatusExact,hr] at hq
  exact (Nat.add_sub_cancel _ _).symm.trans hq

/-- An alternative finite receipt certificate using actual canonical
tag/child records. The numeric argument indices are never consulted
by the evaluator, only the atom admission/comparison guards. -/
inductive TraceAdmits (k : Nat) : Nat→Address→Prop where
  | atom {q : Nat} (i : Nat) : TagAt q 6 → i<k → TraceAdmits k q (.indexed (2*i) .unit)
  | one {q : Nat} : TagAt q 1 → TraceAdmits k q .unit
  | left {q q' : Nat} {a : Address} : TagAt q 2 → ChildAt q 2 0 q' → TraceAdmits k q' a → TraceAdmits k q (.left a)
  | right {q q' : Nat} {a : Address} : TagAt q 2 → ChildAt q 2 1 q' → TraceAdmits k q' a → TraceAdmits k q (.right a)
  | product {q r s : Nat} {a b : Address} :
      TagAt q 3 → ChildAt q 2 1 r → ChildAt q 2 0 s → TraceAdmits k r a → TraceAdmits k s b →
      TraceAdmits k q (.product a b)
  | exp {q q' : Nat} {xs : List Address} :
      TagAt q 4 → ChildAt q 1 0 q' → (∀ x∈xs,TraceAdmits k q' x) →
      xs.Pairwise (fun x y=>Address.before x y=false) → TraceAdmits k q (Address.exponent xs)
  | indexed {q q' n : Nat} {a : Address} :
      TagAt q 5 → ChildAt q 2 n q' → TraceAdmits k q' a → TraceAdmits k q (.indexed (2*n+1) a)

theorem traceAdmitsSound {k : Nat} {q : Nat} {a : Address} (h : TraceAdmits k q a) :
    ∀ {t : Term} {m : MarkedValue} {s : Shape},q=code t→MarkedRealizes t m→ShapeTraversal s m→Coord k s a := by
  induction h with
  | atom i ht hi=>
    intro t m s eq hm hs
    rw [eq] at ht
    have e:=tagAtExact hm hs ht
    cases s <;> simp [Shape.tag] at e
    exact .atom i hi
  | one ht=>
    intro t m s eq hm hs
    rw [eq] at ht
    have e:=tagAtExact hm hs ht
    cases s <;> simp [Shape.tag] at e
    exact .one
  | left ht hc ha ih=>
    intro t m s eq hm hs
    rw [eq] at ht hc
    have e:=tagAtExact hm hs ht
    cases s <;> simp [Shape.tag] at e
    obtain ⟨u,w,eu,hw,hr⟩:=childAtExact hm hs (.addLeft _ _) hc
    exact .left (ih eu.symm hr hw)
  | right ht hc ha ih=>
    intro t m s eq hm hs
    rw [eq] at ht hc
    have e:=tagAtExact hm hs ht
    cases s <;> simp [Shape.tag] at e
    obtain ⟨u,w,eu,hw,hr⟩:=childAtExact hm hs (.addRight _ _) hc
    exact .right (ih eu.symm hr hw)
  | product ht hc hd ha hb ia ib=>
    intro t m s eq hm hs
    rw [eq] at ht hc hd
    have e:=tagAtExact hm hs ht
    cases s <;> simp [Shape.tag] at e
    obtain ⟨u,w,eu,hw,hr⟩:=childAtExact hm hs (.productRight _ _) hc
    obtain ⟨v,z,ev,hz,hs'⟩:=childAtExact hm hs (.productLeft _ _) hd
    exact .product (ia eu.symm hr hw) (ib ev.symm hs' hz)
  | exp ht hc ha hs' ih=>
    intro t m s eq hm hs
    rw [eq] at ht hc
    have e:=tagAtExact hm hs ht
    cases s <;> simp [Shape.tag] at e
    obtain ⟨u,w,eu,hw,hr⟩:=childAtExact hm hs (.exp _) hc
    exact .exp (fun x hx=>ih x hx eu.symm hr hw) hs'
  | indexed ht hc ha ih=>
    intro t m s eq hm hs
    rw [eq] at ht hc
    have e:=tagAtExact hm hs ht
    cases s <;> simp [Shape.tag] at e
    obtain ⟨u,w,eu,hw,hr⟩:=childAtExact hm hs (.indexed _ _) hc
    exact .indexed (ih eu.symm hr hw)

theorem traceAdmitsComplete {k : Nat} {s : Shape} {a : Address} (h : Coord k s a) :
    ∀ {t : Term} {m : MarkedValue},MarkedRealizes t m→ShapeTraversal s m→TraceAdmits k (code t) a := by
  induction h with
  | atom i hi=>intro t m hm hs;exact .atom i (tagAtActual hm hs) hi
  | one=>intro t m hm hs;exact .one (tagAtActual hm hs)
  | left ha ih=>
    intro t m hm hs
    obtain ⟨q,hq⟩:=childAtActual hm hs (.addLeft _ _)
    obtain ⟨u,w,eu,hw,hr⟩:=childAtExact hm hs (.addLeft _ _) hq
    exact .left (tagAtActual hm hs) hq (eu ▸ ih hr hw)
  | right ha ih=>
    intro t m hm hs
    obtain ⟨q,hq⟩:=childAtActual hm hs (.addRight _ _)
    obtain ⟨u,w,eu,hw,hr⟩:=childAtExact hm hs (.addRight _ _) hq
    exact .right (tagAtActual hm hs) hq (eu ▸ ih hr hw)
  | product ha hb ia ib=>
    intro t m hm hs
    obtain ⟨q,hq⟩:=childAtActual hm hs (.productRight _ _)
    obtain ⟨r,hr⟩:=childAtActual hm hs (.productLeft _ _)
    obtain ⟨u,w,eu,hw,hu⟩:=childAtExact hm hs (.productRight _ _) hq
    obtain ⟨v,z,ev,hz,hv⟩:=childAtExact hm hs (.productLeft _ _) hr
    exact .product (tagAtActual hm hs) hq hr (eu ▸ ia hu hw) (ev ▸ ib hv hz)
  | exp ha he ih=>
    intro t m hm hs
    obtain ⟨q,hq⟩:=childAtActual hm hs (.exp _)
    obtain ⟨u,w,eu,hw,hu⟩:=childAtExact hm hs (.exp _) hq
    exact .exp (tagAtActual hm hs) hq (fun x hx=>eu ▸ ih x hx hu hw) he
  | indexed ha ih=>
    intro t m hm hs
    rename_i f n a
    obtain ⟨q,hq⟩:=childAtActual hm hs (.indexed f n)
    obtain ⟨u,w,eu,hw,hu⟩:=childAtExact hm hs (.indexed f n) hq
    exact .indexed (tagAtActual hm hs) hq (eu ▸ ih hu hw)

theorem traceAdmitsExact {t : Term} {m : MarkedValue} {s : Shape} (hm : MarkedRealizes t m) (hs : ShapeTraversal s m)
    (k : Nat) (a : Address) : TraceAdmits k (code t) a ↔ Coord k s a :=
  ⟨fun h=>traceAdmitsSound h rfl hm hs,fun h=>traceAdmitsComplete h hm hs⟩

#print axioms traceAdmitsExact

/-- Standard-model exact coordinate parity of the two presentations,
with unchanged structural comparison and support. -/
theorem actualStageTraceExact {g b k : Nat} {t : Term}
    (ht : openStageTraversal g b=some t) (a : Address) :
    TraceAdmits k (code t) a ↔ StageAdmits g b k a := by
  obtain ⟨m,hs,hm⟩:=openStageTraversalRealizes ht
  rw [traceAdmitsExact hm hs]
  unfold openStageTraversal at ht
  cases he : openStageTerm g b with
  | none=>simp [he] at ht
  | some term=>
    obtain ⟨v,hv,hshape⟩:=stageShapeExact he
    rw [ShapeMeaning.coordExact hshape k]
    constructor
    · intro ha
      exact .intro he hv ha
    · intro ha
      cases ha with
      | intro he' hv' ha=>
        rw [he] at he'
        cases he'
        have eq:=Run.unique hv' hv
        exact eq ▸ ha

#print axioms actualStageTraceExact
end NativeLongAsk.OrderSemantic.OpenAggregate
