import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativeSupport
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinCollapseWellFounded
noncomputable section
variable {B : Base} {r : Q B→Q B→Prop}

/-- Coded tail preserving source-visible well-founded support domains.
The argument order can be ill-founded on the unrestricted total base. -/
structure Tail (B : Base) (r : Q B→Q B→Prop) where
  valid : Q B→Prop
  before : Q B→Q B→Prop
  support : Q B→Q B→Prop
  validVisible : UnaryVisible B valid
  beforeVisible : BinaryVisible B before
  supportVisible : BinaryVisible B support
  preserve : ∀ P : Q B→Prop,UnaryVisible B P→NoBad B (Restrict P r)→
      NoBad B (Restrict (fun t=>valid t ∧ Supports support P t) before)

namespace Combined
variable (U : UModel B r) (E : (extSpec B).Scan) (T : Tail B r)

def USupport (p t : Q B) := right t≠0∧ExtSupport.external E (previous (right t)) p
theorem uSupportSeen : BinaryVisible B (USupport E) := by
  intro Y e p t h pt tt
  let w := rightVisible h tt
  exact Form.conj (same w (Term.fixed h 0)).neg (ExtSupport.visible E h (previousVisible h w) pt)

theorem uSupportExact {P : Q B→Prop} (t : Q B) :
    Supports (USupport E) P t↔ExtSupport.labelSupported E P t := by
  by_cases z:right t=0
  · simp [Supports,USupport,ExtSupport.labelSupported,z]
  · simp [Supports,USupport,ExtSupport.labelSupported,ExtSupport.supported,z]

def valid (t : Q B) := (left t=0∧U.valid (right t))∨
  (left t=S 0∧right t=0)∨(left t=S (S 0)∧T.valid (right t))
def before (a b : Q B) := left a < left b∨(left a=left b∧
  ((left a=0∧U.before (right a) (right b))∨
   (left a=S (S 0)∧T.before (right a) (right b))))
def support (p t : Q B) := (left t=0∧USupport E p (right t))∨
  (left t=S (S 0)∧T.support p (right t))

theorem validSeen : UnaryVisible B (valid U T) := by
  intro Y e t h tt
  let i:=leftVisible h tt
  let w:=rightVisible h tt
  let z:=Term.fixed h (0 : Q B)
  let one:=Term.fixed h (S (0 : Q B))
  let two:=Term.fixed h (S (S (0 : Q B)))
  exact Form.disj (Form.conj (same i z) (U.validVisible h w))
    (Form.disj (Form.conj (same i one) (same w z)) (Form.conj (same i two) (T.validVisible h w)))
theorem beforeSeen : BinaryVisible B (before U T) := by
  intro Y e a b h aat bt
  let i:=leftVisible h aat
  let j:=leftVisible h bt
  let x:=rightVisible h aat
  let y:=rightVisible h bt
  exact Form.disj (seenLt i j) (Form.conj (same i j)
    (Form.disj (Form.conj (same i (Term.fixed h 0)) (U.beforeVisible h x y))
      (Form.conj (same i (Term.fixed h (S (S 0)))) (T.beforeVisible h x y))))
theorem supportSeen : BinaryVisible B (support E T) := by
  intro Y e p t h pt tt
  let i:=leftVisible h tt
  let w:=rightVisible h tt
  exact Form.disj (Form.conj (same i (Term.fixed h 0)) (uSupportSeen E h pt w))
    (Form.conj (same i (Term.fixed h (S (S 0)))) (T.supportVisible h pt w))

variable {P : Q B→Prop} (pv : UnaryVisible B P)
variable (rv : BinaryVisible B r) (lin : RelativeCompare.LinearBase r)

include pv rv lin in
theorem preservesRestricted (wf : NoBad B (Restrict P r)) :
    NoBad B (Restrict (fun t=>valid U T t∧Supports (support E T) P t) (before U T)) := by
  have uW := U.preservesRestricted E pv rv lin wf
  have tW := T.preserve P pv wf
  rintro ⟨A,⟨x,hx⟩,step⟩
  let I (i : Q B) := ∃ p,Mem B A p∧left p=i
  have iv : UnaryVisible B I := by
    intro Y e i h it
    apply someQ
    let p:=Term.here B e
    exact Form.conj (memVisible A (h.next .nat) p)
      (same (leftVisible (h.next .nat) p) it.old)
  obtain ⟨i,⟨x,hx,ix⟩,min⟩ := minimal (natNoBad B) iv ⟨left x,x,hx,rfl⟩
  let Img (p : Q B) := ∃ t,Mem B A t∧left t=i∧right t=p
  have mv : UnaryVisible B Img := by
    intro Y e p h pt
    apply someQ
    let t:=Term.here B e
    let hr:=h.next .nat
    exact Form.conj (memVisible A hr t) (Form.conj (same (leftVisible hr t) (Term.fixed hr i))
      (same (rightVisible hr t) pt.old))
  obtain ⟨D,hD⟩ := (unaryPredicate mv).comprehension B.enough
  have cv (p : Q B) : Mem B D p↔Img p := by simpa only [Mem,lit_raw] using hD (raw p)
  have sameIdx {a b : Q B} (ha : Mem B A a) (hb : left b=i) (h : before U T a b) :
      left a=i ∧ ((i=0∧U.before (right a) (right b))∨
       (i=S (S 0)∧T.before (right a) (right b))) := by
    rcases h with h|⟨eq,e⟩
    · exact (min (left a) ⟨a,ha,rfl⟩ (hb ▸ h)).elim
    · have ie := eq.trans hb
      exact ⟨ie,ie ▸ e⟩
  obtain ⟨y,hy,yL,xL,lt⟩ := step x hx
  have idx := sameIdx hy ix lt
  have s0 : (S (S 0) : Q B)≠0 := S_ne_zero _
  have s1 : (S (S 0) : Q B)≠S 0 := fun h=>S_ne_zero _ (S_inj.mp h)
  have z1 : (S 0 : Q B)≠0 := S_ne_zero _
  rcases idx.2 with ⟨iz,_⟩|⟨it,_⟩
  · apply uW
    refine ⟨D,⟨right x,(cv _).mpr ⟨x,hx,ix,rfl⟩⟩,?_⟩
    intro w hw
    obtain ⟨p,hp,ip,rfl⟩ := (cv w).mp hw
    obtain ⟨q,hq,hqL,hpL,hqp⟩ := step p hp
    have eq:=sameIdx hq ip hqp
    have ul (t : Q B) (ti : left t=i) (h : valid U T t∧Supports (support E T) P t) :
        U.valid (right t)∧ExtSupport.labelSupported E P (right t) := by
      have e:=ti.trans iz
      have a:=h.1
      unfold valid at a
      rw [e] at a
      simp [Ne.symm z1,Ne.symm s0] at a
      exact ⟨a,(uSupportExact E _).mp (fun p hp=>h.2 p (.inl ⟨e,hp⟩))⟩
    have bp : U.before (right q) (right p) := by
      rcases eq.2 with h|⟨h,_⟩
      · exact h.2
      · exact (s0 (h.symm.trans iz)).elim
    exact ⟨right q,(cv _).mpr ⟨q,hq,eq.1,rfl⟩,ul _ eq.1 hqL,ul _ ip hpL,bp⟩
  · apply tW
    refine ⟨D,⟨right x,(cv _).mpr ⟨x,hx,ix,rfl⟩⟩,?_⟩
    intro w hw
    obtain ⟨p,hp,ip,rfl⟩ := (cv w).mp hw
    obtain ⟨q,hq,hqL,hpL,hqp⟩ := step p hp
    have eq:=sameIdx hq ip hqp
    have tl (t : Q B) (ti : left t=i) (h : valid U T t∧Supports (support E T) P t) :
        T.valid (right t)∧Supports T.support P (right t) := by
      have e:=ti.trans it
      have a:=h.1
      unfold valid at a
      rw [e] at a
      simp [s0,s1] at a
      exact ⟨a,fun p hp=>h.2 p (.inr ⟨e,hp⟩)⟩
    have bp : T.before (right q) (right p) := by
      rcases eq.2 with ⟨h,_⟩|h
      · exact (s0 (it.symm.trans h)).elim
      · exact h.2
    exact ⟨right q,(cv _).mpr ⟨q,hq,eq.1,rfl⟩,tl _ eq.1 hqL,tl _ ip hpL,bp⟩

#print axioms preservesRestricted
end Combined
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

