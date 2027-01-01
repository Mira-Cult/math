import OpenTraversalAtomRules
import OpenAggregatePrefixAdmission
import OpenTraversalDecoratedVisibility

/-! The actual relabeling maps support membership exactly to roster
values, in arbitrary source models and for every admitted receipt. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}
local notation "L" => Aperture.PRA.lit
local notation "tag" => ModelAddress.tag

def AtomParity (w a : Q B) := ∀ x,atomsM (relabelM a w) x=O ↔
  ∃ i,i<ₚ Packed.Rows.width w∧atomsM a i=O∧Packed.Rows.slot i w=x

theorem atomUnit (w : Q B) : AtomParity w Z := by
  intro x
  rw [relabelUnit,atomsUnit]
  exact ⟨fun e=>False.elim (zeroNeOne e),fun ⟨i,_,hi,_⟩=>False.elim (zeroNeOne ((atomsUnit i).symm.trans hi))⟩

theorem atomSum {w a : Q B} (h : AtomParity w a) (t : Q B) (ht:t=Z∨t=O) :
    AtomParity w (mkAddress t a) := by
  intro x
  rcases ht with rfl|rfl
  · rw [relabelLeft (mkAddressNonzero _ _) (mkAddressTag _ _),mkAddressPayload,atomsSum _ _ _ (.inl rfl),h]
    exact exists_congr (fun i=>and_congr_right (fun _=>and_congr_left (fun _=>by rw [atomsSum _ _ _ (.inl rfl)])))
  · rw [relabelRight (mkAddressNonzero _ _) (mkAddressTag _ _),mkAddressPayload,atomsSum _ _ _ (.inr rfl),h]
    exact exists_congr (fun i=>and_congr_right (fun _=>and_congr_left (fun _=>by rw [atomsSum _ _ _ (.inr rfl)])))

theorem atomBinary {w a b : Q B} (ha : AtomParity w a) (hb : AtomParity w b) (t : Q B) (ht:t=L 2∨t=L 4) :
    AtomParity w (mkBinaryAddress t a b) := by
  intro x
  have rel : relabelM (mkBinaryAddress t a b) w=mkBinaryAddress t (relabelM a w) (relabelM b w) := by
    rcases ht with rfl|rfl
    · rw [relabelProduct (a:=mkBinaryAddress (L 2) a b) (w:=w) (mkAddressNonzero _ _) (mkAddressTag _ _),mkBinaryLeft,mkBinaryRight]
    · rw [relabelExpCons (a:=mkBinaryAddress (L 4) a b) (w:=w) (mkAddressNonzero _ _) (mkAddressTag _ _),mkBinaryLeft,mkBinaryRight]
  rw [rel,atomsBinary _ _ _ _ ht,ha,hb]
  constructor
  · rintro (⟨i,hi,he,eq⟩|⟨i,hi,he,eq⟩)
    · exact ⟨i,hi,(atomsBinary _ _ _ _ ht).mpr (.inl he),eq⟩
    · exact ⟨i,hi,(atomsBinary _ _ _ _ ht).mpr (.inr he),eq⟩
  · rintro ⟨i,hi,he,eq⟩
    exact ((atomsBinary _ _ _ _ ht).mp he).imp (fun e=>⟨i,hi,e,eq⟩) (fun e=>⟨i,hi,e,eq⟩)

theorem atomNil (w : Q B) : AtomParity w expNil := by
  intro x
  rw [relabelExpNilExact]
  change atomsM (mkAddress (L 3) Z) x=O↔_
  rw [atomsNil]
  exact ⟨fun e=>False.elim (zeroNeOne e),fun ⟨i,_,hi,_⟩=>False.elim (zeroNeOne ((atomsNil i).symm.trans hi))⟩

theorem atomIndexed {w a : Q B} (h : AtomParity w a) (j : Q B) (hj:parity j=O) :
    AtomParity w (mkBinaryAddress (L 5) j a) := by
  intro x
  have hp:parity (child0 (mkBinaryAddress (L 5) j a))=O:=by rwa [mkBinaryLeft]
  rw [relabelIndexed (a:=mkBinaryAddress (L 5) j a) (w:=w) (mkAddressNonzero _ _) (mkAddressTag _ _) hp,mkBinaryLeft,mkBinaryRight,atomsIndexed _ _ _ hj,h]
  exact exists_congr (fun i=>and_congr_right (fun _=>and_congr_left (fun _=>by rw [atomsIndexed _ _ _ hj])))

theorem atomEven {w j : Q B} (hj:parity j=Z) (hw:half j<ₚ Packed.Rows.width w) :
    AtomParity w (mkBinaryAddress (L 5) j Z) := by
  intro x
  have hp:parity (child0 (mkBinaryAddress (L 5) j Z))=Z:=by rwa [mkBinaryLeft]
  have hz:child1 (mkBinaryAddress (L 5) j Z)=Z:=mkBinaryRight _ _ _
  rw [relabelAtom (a:=mkBinaryAddress (L 5) j Z) (w:=w) (mkAddressNonzero _ _) (mkAddressTag _ _) hp hz,mkBinaryLeft,atomsEven _ _ (parityEven _),halfEven]
  constructor
  · intro eq
    exact ⟨half j,hw,(atomsEven _ _ hj).mpr rfl,eq⟩
  · rintro ⟨i,hi,e,eq⟩
    exact ((atomsEven _ _ hj).mp e).symm ▸ eq

theorem localAtomParity {w q a : Q B} (ha : Valid (Packed.Rows.width w) q a)
    (ih : ∀ q' u,u<a→Valid (Packed.Rows.width w) q' u→AtomParity w u) : AtomParity w a := by
  obtain ⟨o,ho,va⟩:=positionView ha
  rcases openViewRange va with e|e|e|e|e|e
  · rw [openUnitView va e];exact atomUnit _
  · obtain ⟨na,ta,p,hp,hv⟩ := (openSumView va e)
    have h:=ih _ _ ((praLtBridge _ _).mp (childBounds na).1) hv
    rw [←mkAddressRec a na]
    exact atomSum h _ ta
  · obtain ⟨na,ta,⟨p,hp,hv⟩,⟨r,hr,hw⟩⟩:=openProductView va e
    have b:=childBounds na
    have hl:=ih _ _ ((praLtBridge _ _).mp b.2.1) hv
    have hr:=ih _ _ ((praLtBridge _ _).mp b.2.2) hw
    rw [←mkBinaryRec a na]
    exact atomBinary hl hr _ (.inl ta)
  · rcases openExpView va e with ⟨rfl,_⟩|⟨na,ta,⟨p,hp,hv⟩,hw,_⟩
    · exact atomNil _
    · have b:=childBounds na
      have hl:=ih _ _ ((praLtBridge _ _).mp b.2.1) hv
      have hr:=ih _ _ ((praLtBridge _ _).mp b.2.2) hw
      rw [←mkBinaryRec a na]
      exact atomBinary hl hr _ (.inr ta)
  · obtain ⟨na,ta,pa,⟨p,hp,hv⟩⟩:=openIndexedView va e
    have h:=ih _ _ ((praLtBridge _ _).mp (childBounds na).2.2) hv
    rw [←mkBinaryRec a na,ta]
    exact atomIndexed h _ pa
  · obtain ⟨na,ta,pa,zz,lt⟩:=openAtomView va e
    rw [←mkBinaryRec a na,ta,zz]
    exact atomEven pa ((praLtBridge _ _).mpr lt)

def AtomParityBound (w n : Q B) := ∀ q a,a≤n→Valid (Packed.Rows.width w) q a→AtomParity w a

theorem atomParityBoundSeen (w : Q B) : Predicate B (AtomParityBound w) := by
  apply allQ; apply allQ
  have h:=((root.next .nat).next .nat).next .nat
  let n:=((Term.here B base).old (s:=.nat)).old (s:=.nat)
  let q:=(Term.here B (ext .nat base)).old (s:=.nat)
  let a:=Term.here B (ext .nat (ext .nat base))
  let tw:=Term.fixed h w
  apply Form.arr (seenLe a n)
  apply Form.arr (openValidSeen h (widthVisible h tw) q a)
  apply allQ
  have hr:=h.next .nat
  let x:=Term.here B (ext .nat (ext .nat (ext .nat base)))
  let p:=same (termPRA2 atomsMemberPR (relabelVisible a.old tw.old) x) (Term.fixed hr O)
  have qq : Form B.table (ext .nat (ext .nat (ext .nat (ext .nat base)))) (fun y=>∃ i,i<ₚ Packed.Rows.width w∧atomsM (Numerics.lit B y.snd.fst) i=O∧Packed.Rows.slot i w=Numerics.lit B y.fst) := by
    apply someQ
    let i:=Term.here B (ext .nat (ext .nat (ext .nat (ext .nat base))))
    have rich:=hr.next .nat
    exact Form.conj ((seenLt i (widthVisible rich tw.old.old)).iffOf fun _=>(praLtBridge _ _).symm)
      (Form.conj (same (termPRA2 atomsMemberPR a.old.old i) (Term.fixed rich O))
        (same (slotVisible i tw.old.old) x.old))
  exact (Form.conj (Form.arr p qq) (Form.arr qq p)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem atomParityBound (w n : Q B) : AtomParityBound w n := by
  apply strongQ (atomParityBoundSeen w) _ n
  intro m ih q a hm ha
  apply localAtomParity ha
  intro q' u lt hu
  exact ih u (lt_le_trans lt hm) q' u (le_refl _) hu

theorem atomParity {w q a : Q B} (ha : Valid (Packed.Rows.width w) q a) : AtomParity w a :=
  atomParityBound w a q a (le_refl _) ha

#print axioms atomParity
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
