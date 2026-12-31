import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinRelativePreservation
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinSetRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinCollapseWellFounded FiniteOrderAnalysis.HenkinExponentOrder
open ClassicalBuchholz.FullNumeric.ModelSyntax
open ClassicalBuchholz.FullObject.Compare (packedLT packedLE strongInduction)
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}

def boundSpec (B : Base) : ScanSpec B where
  take n j := n<j
  takeVisible _ := seenLt
  enter _ j := j≠0
  enterVisible h _ j := (same j (Term.fixed h 0)).neg
  emit j _ := j
  emitVisible _ j _ := j

def bounded (K : (boundSpec B).Scan) (n w : Q B) := ¬∃ q,K.contains n w q

theorem boundedSeen (K : (boundSpec B).Scan) : BinaryVisible B (bounded K) := by
  intro Y a n w h nt wt
  apply Form.neg
  apply someQ
  exact K.visible (h.next .nat) nt.old wt.old (Term.here B a)

theorem boundedZero (K : (boundSpec B).Scan) (n : Q B) : bounded K n 0 :=
  fun ⟨q,h⟩=>K.zero n q h

theorem boundedNode (K : (boundSpec B).Scan) (n j a t : Q B) :
    bounded K n (node j a t) ↔ bounded K n t ∧ j ≤ n ∧ (j≠0→bounded K n a) := by
  have eq : ∀ q,K.contains n (node j a t) q ↔ K.contains n t q ∨ (n<j∧j=q) ∨ (j≠0∧K.contains n a q) := by
    intro q
    rw [ScanSpec.Scan.onNode]
    rfl
  constructor
  · intro h
    have hj : j ≤ n := by
      rcases Numerics.trichotomy j n with h|e|h'
      · exact lt_le h
      · exact e ▸ Numerics.le_refl _
      · exact (h ⟨j,(eq _).mpr (.inr (.inl ⟨h',rfl⟩))⟩).elim
    exact ⟨fun ⟨q,hq⟩=>h ⟨q,(eq _).mpr (.inl hq)⟩,hj,
      fun nz ⟨q,hq⟩=>h ⟨q,(eq _).mpr (.inr (.inr ⟨nz,hq⟩))⟩⟩
  · rintro ⟨ht,hj,ha⟩ ⟨q,hq⟩
    rcases (eq _).mp hq with h|⟨h,_⟩|⟨nz,h⟩
    · exact ht ⟨q,h⟩
    · exact Numerics.not_lt hj h
    · exact ha nz ⟨q,h⟩

def previous (x : Q B) := Aperture.PRA.P x
theorem previousVisible : VisibleMap B previous := fun _ t=>Term.one Aperture.Code.pred t
theorem previousSucc (x : Q B) : previous (S x)=x := by
  rw [←succExact]
  exact Aperture.PRA.predS x

variable {r : Q B→Q B→Prop} (C : RelativeCompare B r) (T : ExposureTables B) (L : LegalTable C T.genTable)
variable (K : (boundSpec B).Scan)

def labelLegal (p : Q B) := left p≠0∧(right p=0 ∨
    (right p≠0∧L.legal (previous (right p))∧bounded K (left p) (previous (right p))))
def labelBefore (p q : Q B) := left p < left q ∨ (left p=left q∧right p≠0∧
    (right q=0∨(right q≠0∧C.lt (previous (right p)) (previous (right q)))))

theorem labelLegalSeen : UnaryVisible B (labelLegal C T L K) := by
  intro Y a p h pt
  let i:=leftVisible h pt
  let x:=rightVisible h pt
  let y:=previousVisible h x
  let z:=Term.fixed h (0 : Q B)
  exact Form.conj (same i z).neg (Form.disj (same x z) (Form.conj (same x z).neg
    (Form.conj (L.visible h y) (boundedSeen K h i y))))

theorem labelBeforeSeen : BinaryVisible B (labelBefore C) := by
  intro Y a p q h pt qt
  let i:=leftVisible h pt
  let j:=leftVisible h qt
  let x:=rightVisible h pt
  let y:=rightVisible h qt
  let z:=Term.fixed h (0 : Q B)
  exact Form.disj (seenLt i j) (Form.conj (same i j) (Form.conj (same x z).neg
    (Form.disj (same y z) (Form.conj (same y z).neg (C.visible h (previousVisible h x) (previousVisible h y))))))

theorem labelWF (hW : NoBad B (Restrict L.legal C.lt)) :
    NoBad B (Restrict (labelLegal C T L K) (labelBefore C)) := by
  rintro ⟨A,⟨q,hq⟩,step⟩
  let Index (i : Q B) := ∃ p,Mem B A p ∧ left p=i
  have vis : UnaryVisible B Index := by
    intro Y a i h it
    apply someQ
    let p:=Term.here B a
    let hr:=h.next .nat
    exact Form.conj (memVisible A hr p) (same (leftVisible hr p) it.old)
  obtain ⟨i,⟨p,hp,eq⟩,min⟩:=minimal (natNoBad B) vis ⟨left q,q,hq,rfl⟩
  obtain ⟨b,hb,bL,pL,hbp⟩:=step p hp
  rcases hbp with h|⟨be,nz,_⟩
  · exact min (left b) ⟨b,hb,rfl⟩ (eq ▸ h)
  · let Img (x : Q B) := ∃ p,Mem B A p∧left p=i∧right p≠0∧previous (right p)=x
    have iv : UnaryVisible B Img := by
      intro Y a x h xt
      apply someQ
      let p:=Term.here B a
      let hr:=h.next .nat
      exact Form.conj (memVisible A hr p) (Form.conj (same (leftVisible hr p) (Term.fixed hr i))
        (Form.conj (same (rightVisible hr p) (Term.fixed hr 0)).neg (same (previousVisible hr (rightVisible hr p)) xt.old)))
    obtain ⟨D,hD⟩ := (unaryPredicate iv).comprehension B.enough
    have cv (x : Q B) : Mem B D x↔Img x := by simpa only [Mem,lit_raw] using hD (raw x)
    apply hW
    refine ⟨D,⟨previous (right b),(cv _).mpr ⟨b,hb,be.trans eq,nz,rfl⟩⟩,?_⟩
    intro x hx
    obtain ⟨p,hp,ep,pnz,xp⟩ := (cv x).mp hx
    obtain ⟨b,hb,bL,pL,hbp⟩ := step p hp
    rcases hbp with h|⟨be,bnz,pe|⟨_,bp⟩⟩
    · exact (min (left b) ⟨b,hb,rfl⟩ (ep ▸ h)).elim
    · exact (pnz pe).elim
    · have bl := bL.2.resolve_left bnz
      have pl := pL.2.resolve_left pnz
      exact ⟨previous (right b),(cv _).mpr ⟨b,hb,be.trans ep,bnz,rfl⟩,
        bl.2.1,xp ▸ pl.2.1,xp ▸ bp⟩

structure UModel (B : Base) (r : Aperture.Names.Mixed.Numerics.Q B→Aperture.Names.Mixed.Numerics.Q B→Prop) where
  compare : RelativeCompare B r
  tables : ExposureTables B
  legal : LegalTable compare tables.genTable
  bounds : (boundSpec B).Scan

theorem existsUModel {r : Q B→Q B→Prop} (rv : BinaryVisible B r) : Nonempty (UModel B r) := by
  obtain ⟨C⟩ := existsCompare rv
  obtain ⟨ch⟩ := (childrenSpec B).existsScan
  obtain ⟨ex⟩ := (exposureSpec B).existsScan
  obtain ⟨gen⟩ := (generatorSpec B).existsScan
  obtain ⟨L⟩ := existsLegal C rv gen
  obtain ⟨K⟩ := (boundSpec B).existsScan
  exact ⟨⟨C,⟨ch,ex,gen⟩,L,K⟩⟩

namespace UModel
variable {r : Q B→Q B→Prop} (U : UModel B r)
abbrev valid := labelLegal U.compare U.tables U.legal U.bounds
abbrev before := labelBefore U.compare
theorem validVisible : UnaryVisible B U.valid := labelLegalSeen _ _ _ _
theorem beforeVisible : BinaryVisible B U.before := labelBeforeSeen _
theorem wf (rv : BinaryVisible B r) (lin : RelativeCompare.LinearBase r) (rwf : NoBad B r) :
    NoBad B (Restrict U.valid U.before) :=
  labelWF _ _ _ _ (legalWF _ rv lin _ _ rwf)
end UModel

#print axioms existsUModel
#print axioms UModel.wf
#print axioms boundedNode
#print axioms labelWF
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

