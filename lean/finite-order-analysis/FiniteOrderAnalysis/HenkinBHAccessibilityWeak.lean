import FiniteOrderAnalysis.HenkinDefinableOrders

/-! Source-visible minimal bad root argument for finite BH syntax.
No semantic ordinal rank is assumed. -/
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinBHAccessibilityWeak
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}

def PointBad (R : Q B→Q B→Prop) (x : Q B) : Prop :=
  ∃ A : Nat, Mem B A x∧∀ z,Mem B A z→∃ y,Mem B A y∧R y z

def Good (R : Q B→Q B→Prop) (x : Q B) : Prop := ¬PointBad R x

theorem pointBadVisible {R : Q B→Q B→Prop} (hR : BinaryVisible B R) :
    UnaryVisible B (PointBad R) := by
  intro Y a x hr tx
  apply Form.some (s:=.real) (F:=fun A j=>Mem B A (x j)∧∀ z,Mem B A z→∃ y,Mem B A y∧R y z) B.enough
  have ha:=Atom.fresh .real a
  apply Form.conj (memSeen ha tx.old)
  apply allQ
  apply Form.arr (memSeen ha.old (Term.here B _))
  apply someQ
  apply Form.conj (memSeen ha.old.old (Term.here B _))
  exact hR (((hr.next .real).next .nat).next .nat) (Term.here B _) (Term.here B (ext .real a)).old

theorem goodVisible {R : Q B→Q B→Prop} (hR : BinaryVisible B R) :
    UnaryVisible B (Good R) := fun h t=>(pointBadVisible hR h t).neg

theorem goodDown {R : Q B→Q B→Prop} {x y : Q B} (hx : Good R x) (hy : R y x) :
    Good R y := by
  rintro ⟨A,hay,step⟩
  let P (z : Q B) := Mem B A z∨z=x
  have pv : UnaryVisible B P := fun h t=>Form.disj (memVisible A h t) (same t (Term.fixed h x))
  obtain ⟨C,hC⟩:=(unaryPredicate pv).comprehension B.enough
  have cv (z : Q B) : Mem B C z ↔ P z := by simpa only [Mem,lit_raw] using hC (raw z)
  apply hx
  refine ⟨C,(cv x).mpr (Or.inr rfl),?_⟩
  intro z hz
  rcases (cv z).mp hz with h|rfl
  · obtain ⟨w,hw,hwz⟩:=step z h
    exact ⟨w,(cv w).mpr (Or.inl hw),hwz⟩
  · exact ⟨y,(cv y).mpr (Or.inl hay),hy⟩

theorem noBadOfGood {R : Q B→Q B→Prop}
    (h : ∀ x,(∃ y,R y x)→Good R x) : NoBad B R := by
  rintro ⟨A,⟨x,hx⟩,steps⟩
  obtain ⟨y,_,hyx⟩:=steps x hx
  exact h x ⟨y,hyx⟩ ⟨A,hx,steps⟩

structure Grammar (B : Base) where
  legal : Q B→Prop
  order : Q B→Q B→Prop
  support : Q B→Q B→Prop
  traceBefore : Q B→Q B→Prop
  size : Q B→Q B
  legalSeen : UnaryVisible B legal
  orderSeen : BinaryVisible B order
  supportSeen : BinaryVisible B support
  traceSeen : BinaryVisible B traceBefore
  sizeSeen : VisibleMap B size
  orderLegal : ∀ {a b},order a b→legal a∧legal b
  supportLegal : ∀ {x y},legal x→support y x→legal y
  supportSize : ∀ {x y},legal x→support y x→size y<size x
  compare : ∀ {a b},order a b→
    (traceBefore a b ∧ ∀ y,support y a→order y b) ∨
      ∃ y,support y b ∧ (a=y∨order a y)

namespace Grammar
variable (G : Grammar B)
def RootGood (x : Q B) : Prop := G.legal x∧∀ y,G.support y x→Good G.order y

theorem rootGoodSeen : UnaryVisible B G.RootGood := by
  intro Y a x hr tx
  apply Form.conj (G.legalSeen hr tx)
  apply allQ
  have rich:=hr.next .nat
  have y:=Term.here B a
  exact Form.arr (G.supportSeen rich y tx.old) (goodVisible G.orderSeen rich y)

def TraceOnGood (x y : Q B) : Prop :=
    G.RootGood x∧G.RootGood y∧G.traceBefore x y

theorem traceOnGoodSeen : BinaryVisible B G.TraceOnGood := by
  intro Y a x y hr tx ty
  exact Form.conj (G.rootGoodSeen hr tx) (Form.conj (G.rootGoodSeen hr ty) (G.traceSeen hr tx ty))

theorem noBadOfTrace (traceWF : NoBad B G.TraceOnGood) : NoBad B G.order := by
  have hg (x : Q B) : G.RootGood x→Good G.order x := by
    apply Classical.byContradiction
    intro hn
    have ne : ∃ a,G.RootGood a∧¬Good G.order a := by
      refine ⟨x,?_,?_⟩
      · apply Classical.byContradiction
        intro h;exact hn (fun px=>False.elim (h px))
      · intro h;exact hn (fun _=>h)
    have badRootSeen : UnaryVisible B (fun a=>G.RootGood a∧¬Good G.order a) :=
      fun h t=>Form.conj (G.rootGoodSeen h t) (goodVisible G.orderSeen h t).neg
    obtain ⟨b,hb,minb⟩:=minimal traceWF badRootSeen ne
    have e : PointBad G.order b := Classical.byContradiction hb.2
    obtain ⟨A,hAb,step⟩:=e
    obtain ⟨a,hAa,hab⟩:=step b hAb
    let P (z : Q B) := G.order z b∧¬Good G.order z
    have pv : UnaryVisible B P := fun h t=>Form.conj
      (G.orderSeen h t (Term.fixed h b)) (goodVisible G.orderSeen h t).neg
    let S (n : Q B) := ∃ z,P z∧G.size z=n
    have sv : UnaryVisible B S := by
      intro Y a n h tn
      apply someQ
      have z:=Term.here B a
      have rich:=h.next .nat
      exact Form.conj (pv rich z) (same (G.sizeSeen rich z) tn.old)
    have pA : P a := ⟨hab,fun ha=>ha ⟨A,hAa,step⟩⟩
    obtain ⟨n,⟨c,hc,hcn⟩,minn⟩:=leastQ (unaryPredicate sv) (show ∃ n,S n from ⟨G.size a,a,pA,rfl⟩)
    rcases G.compare hc.1 with ⟨tr,below⟩|⟨y,hy,eq|lt⟩
    · have hcRoot : G.RootGood c := by
        refine ⟨(G.orderLegal hc.1).1,?_⟩
        intro z hz
        apply Classical.byContradiction
        intro ng
        have lt:=G.supportSize (G.orderLegal hc.1).1 hz
        exact minn (G.size z) (hcn ▸ lt) ⟨z,⟨below z hz,ng⟩,rfl⟩
      exact minb c ⟨hcRoot,hc.2⟩ ⟨hcRoot,hb.1,tr⟩
    · exact hc.2 (eq.symm ▸ hb.1.2 y hy)
    · exact hc.2 (goodDown (hb.1.2 y hy) lt)
  apply noBadOfGood
  intro x hx
  apply Classical.byContradiction
  intro h
  let P (z : Q B) := G.legal z∧¬Good G.order z
  have pv : UnaryVisible B P := fun hr t=>Form.conj (G.legalSeen hr t) (goodVisible G.orderSeen hr t).neg
  let S (n : Q B) := ∃ z,P z∧G.size z=n
  have sv : UnaryVisible B S := by
    intro Y a n hr tn
    apply someQ
    have z:=Term.here B a
    have rich:=hr.next .nat
    exact Form.conj (pv rich z) (same (G.sizeSeen rich z) tn.old)
  have px : P x := by obtain ⟨y,hy⟩:=hx; exact ⟨(G.orderLegal hy).2,h⟩
  obtain ⟨n,⟨z,hz,eq⟩,minn⟩:=leastQ (unaryPredicate sv) (show ∃ n,S n from ⟨G.size x,x,px,rfl⟩)
  apply hz.2
  apply hg
  refine ⟨hz.1,?_⟩
  intro y hy
  apply Classical.byContradiction
  intro h
  have lt:=G.supportSize hz.1 hy
  exact minn (G.size y) (eq ▸ lt) ⟨y,⟨G.supportLegal hz.1 hy,h⟩,rfl⟩

#print axioms noBadOfTrace
end Grammar
end
end FiniteOrderAnalysis.HenkinBHAccessibilityWeak

