import FiniteOrderAnalysis.HenkinBHInsertion

/-! Internal largest-code induction for the two-clause comparator.
The sole structural premise is comparison of actual finite traces
on the already linearly ordered proper supports. -/
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinBHLinearity
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderClosure
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.BHOrderInsertion FiniteOrderAnalysis.HenkinBHInsertion
noncomputable section
variable {B : Base}

def Linear (R : Q B→Q B→Prop) (D : Q B→Prop) : Prop :=
  (∀ a,D a→¬R a a)∧
  (∀ a b,D a→D b→(R a b∨a=b∨R b a)∧¬(R a b∧R b a))∧
  ∀ a b c,D a→D b→D c→R a b→R b c→R a c

theorem Linear.mono {R : Q B→Q B→Prop} {D E : Q B→Prop}
    (h : Linear R D) (sub : ∀ a,E a→D a) : Linear R E :=
  ⟨fun a h'=>h.1 a (sub a h'),fun a b ha hb=>h.2.1 a b (sub _ ha) (sub _ hb),
    fun a b c ha hb hc=>h.2.2 a b c (sub _ ha) (sub _ hb) (sub _ hc)⟩

theorem linearVisible {R D : Q B→Q B→Prop}
    (rSeen : BinaryVisible B R) (dSeen : BinaryVisible B D) :
    UnaryVisible B (fun n=>Linear R (D n)) := by
  intro Y a n hr tn
  apply Form.conj
  · apply allQ
    have h:=hr.next .nat
    have x:=Term.here B a
    exact Form.arr (dSeen h tn.old x) (rSeen h x x).neg
  · apply Form.conj
    · apply allQ
      apply allQ
      have h:=(hr.next .nat).next .nat
      have x:=(Term.here B a).old (s:=.nat)
      have y:=Term.here B (ext .nat a)
      exact Form.arr (dSeen h tn.old.old x) (Form.arr (dSeen h tn.old.old y)
        (Form.conj (Form.disj (rSeen h x y) (Form.disj (same x y) (rSeen h y x)))
          (Form.conj (rSeen h x y) (rSeen h y x)).neg))
    · apply allQ
      apply allQ
      apply allQ
      have h:=((hr.next .nat).next .nat).next .nat
      have x:=((Term.here B a).old (s:=.nat)).old (s:=.nat)
      have y:=(Term.here B (ext .nat a)).old (s:=.nat)
      have z:=Term.here B (ext .nat (ext .nat a))
      exact Form.arr (dSeen h tn.old.old.old x) (Form.arr (dSeen h tn.old.old.old y)
        (Form.arr (dSeen h tn.old.old.old z) (Form.arr (rSeen h x y) (Form.arr (rSeen h y z) (rSeen h x z)))))

structure Presentation (B : Base) where
  legal : Q B→Prop
  lt : Q B→Q B→Prop
  support : Q B→Q B→Prop
  trace : Q B→Q B→Prop
  legalSeen : UnaryVisible B legal
  ltSeen : BinaryVisible B lt
  supportLegal : ∀ {a x},legal a→support x a→legal x
  supportSize : ∀ {a x},legal a→support x a→x<a
  compare : ∀ {a b},legal a→legal b→
    (lt a b ↔ (trace a b∧∀ x,support x a→lt x b)∨∃ y,support y b∧¬lt y a)
  traceLocal : ∀ t,legal t→Linear lt (fun a=>legal a∧a<t)→
    (¬trace t t)∧
    (∀ a,legal a→a<t→(trace t a∨trace a t)∧¬(trace t a∧trace a t))∧
    ∀ a b,legal a→a<t→legal b→b<t→trace t a→trace a b→trace t b

namespace Presentation
variable (P : Presentation B)

def Old (t a : Q B) : Prop := P.legal a∧a<t
def Bounded (t a : Q B) : Prop := P.legal a∧a≤t

theorem boundedSeen : BinaryVisible B P.Bounded := by
  intro Y a t x hr tt tx
  exact Form.conj (P.legalSeen hr tx) (seenLe tx tt)

theorem oldSeen (t : Q B) : UnaryVisible B (P.Old t) := by
  intro Y a x hr tx
  exact Form.conj (P.legalSeen hr tx) (seenLt tx (Term.fixed hr t))

def context (t : Q B) (ht : P.legal t) (old : Linear P.lt (P.Old t)) : Context (Q B) where
  old := P.Old t
  t := t
  fresh := fun h=>(not_le.mpr h.2) (le_refl _)
  lt := P.lt
  support := P.support
  trace := P.trace
  supportOld := by
    intro x a hx h
    rcases h with h|rfl
    · exact ⟨P.supportLegal h.1 hx,lt_trans (P.supportSize h.1 hx) h.2⟩
    · exact ⟨P.supportLegal ht hx,P.supportSize ht hx⟩
  oldIrrefl := fun h=>old.1 _ h
  oldTrans := fun ha hb hc=>old.2.2 _ _ _ ha hb hc
  oldTri := fun ha hb=>(old.2.1 _ _ ha hb).1
  traceIrrefl := (P.traceLocal t ht old).1
  traceTri := fun ha=>(P.traceLocal t ht old).2.1 _ ha.1 ha.2
  traceTrans := fun ha hb=>(P.traceLocal t ht old).2.2 _ _ ha.1 ha.2 hb.1 hb.2
  compare := by
    intro a b ha hb
    have la : P.legal a:=ha.elim And.left (fun e=>e.symm ▸ ht)
    have lb : P.legal b:=hb.elim And.left (fun e=>e.symm ▸ ht)
    exact P.compare la lb

theorem extend (t : Q B) (old : Linear P.lt (P.Old t)) : Linear P.lt (P.Bounded t) := by
  by_cases ht:P.legal t
  · let C := P.context t ht old
    have h : Linear P.lt C.domain := sourceInsertion C (P.oldSeen t) P.ltSeen (fun h ha=>P.supportSize ha.1 h)
    apply h.mono
    intro a ha
    by_cases eq:a=t
    · exact Or.inr eq
    · exact Or.inl ⟨ha.1,lt_of_le ha.2 eq⟩
  · apply old.mono
    intro a ha
    by_cases eq:a=t
    · exact False.elim (ht (eq ▸ ha.1))
    · exact ⟨ha.1,lt_of_le ha.2 eq⟩

theorem maxTriple (a b c : Q B) : ∃ d, a≤d∧b≤d∧c≤d∧(d=a∨d=b∨d=c) := by
  by_cases ab:a≤b
  · by_cases bc:b≤c
    · exact ⟨c,le_trans ab bc,bc,le_refl _,Or.inr (Or.inr rfl)⟩
    · exact ⟨b,ab,le_refl _,lt_le (not_le.mp bc),Or.inr (Or.inl rfl)⟩
  · by_cases ac:a≤c
    · exact ⟨c,ac,le_trans (lt_le (not_le.mp ab)) ac,le_refl _,Or.inr (Or.inr rfl)⟩
    · exact ⟨a,le_refl _,lt_le (not_le.mp ab),lt_le (not_le.mp ac),Or.inl rfl⟩

theorem linearBound (n : Q B) : Linear P.lt (P.Bounded n) := by
  apply strongQ (unaryPredicate (linearVisible P.ltSeen P.boundedSeen)) _ n
  intro t ih
  apply P.extend t
  refine ⟨?_,?_,?_⟩
  · intro a ha
    exact (ih a ha.2).1 a ⟨ha.1,le_refl _⟩
  · intro a b ha hb
    obtain ⟨d,da,db,_,hd⟩:=maxTriple a b b
    have lt:d<t:=by rcases hd with rfl|rfl|rfl <;> first | exact ha.2 | exact hb.2
    exact (ih d lt).2.1 a b ⟨ha.1,da⟩ ⟨hb.1,db⟩
  · intro a b c ha hb hc
    obtain ⟨d,da,db,dc,hd⟩:=maxTriple a b c
    have lt:d<t:=by rcases hd with rfl|rfl|rfl <;> first | exact ha.2 | exact hb.2 | exact hc.2
    exact (ih d lt).2.2 a b c ⟨ha.1,da⟩ ⟨hb.1,db⟩ ⟨hc.1,dc⟩

theorem linear : Linear P.lt P.legal := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    exact (P.linearBound a).1 a ⟨ha,le_refl _⟩
  · intro a b ha hb
    obtain ⟨d,da,db,_,_⟩:=maxTriple a b b
    exact (P.linearBound d).2.1 a b ⟨ha,da⟩ ⟨hb,db⟩
  · intro a b c ha hb hc
    obtain ⟨d,da,db,dc,_⟩:=maxTriple a b c
    exact (P.linearBound d).2.2 a b c ⟨ha,da⟩ ⟨hb,db⟩ ⟨hc,dc⟩

#print axioms linear
end Presentation
end
end FiniteOrderAnalysis.HenkinBHLinearity
