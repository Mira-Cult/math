import OpenAggregatePrefixParity
import OpenTraversalRosterUnique

/-! An exact arithmetic index word relabels each admitted address
identically. Together with paired equality reflection this proves
injectivity of actual-value relabeling on one sorted roster. -/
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
attribute [local irreducible] Packed.Rows.slot Packed.Rows.width
local notation "L" => Aperture.PRA.lit
local notation "tag" => ModelAddress.tag

def indexWord (w : Q B) := crossRanksM actualLessPR3 (Packed.Rows.width w) w Z Z

theorem indexWordSlot {w i : Q B} (hi:i<ₚ Packed.Rows.width w) :
    Packed.Rows.slot i (indexWord w)=i := by
  unfold indexWord
  rw [crossRanksSlot _ _ _ _ _ hi]
  rw [show Packed.Rows.width (Z:Q B)=Z from Packed.Rows.widthNil,rankCountZeroM,addZ]

theorem indexPair {w : Q B} (h : LocalOrder w w) (sw : Sorted w) :
    PairRanks w w (indexWord w) (indexWord w) := by
  intro i hi j hj
  rw [indexWordSlot hi,indexWordSlot hj]
  have a : inUnion w w (Packed.Rows.slot i w):=.inl ⟨i,hi,rfl⟩
  have b : inUnion w w (Packed.Rows.slot j w):=.inl ⟨j,hj,rfl⟩
  have eq : i=j↔Packed.Rows.slot i w=Packed.Rows.slot j w := by
    refine ⟨fun e=>congrArg (fun x=>Packed.Rows.slot x w) e,?_⟩
    intro e
    rcases sourceNatTri i j with lt|e'|lt
    · have he:=sw i hi j hj ((praLtBridge _ _).mpr lt)
      exact False.elim (h.irrefl _ a (by rw [←e] at he;exact he))
    · exact e'
    · have he:=sw j hj i hi ((praLtBridge _ _).mpr lt)
      exact False.elim (h.irrefl _ b (by rw [e] at he;exact he))
  refine ⟨eq,⟨sw i hi j hj,?_⟩⟩
  intro lt
  rcases sourceNatTri i j with ij|e|ji
  · exact (praLtBridge _ _).mpr ij
  · exact False.elim (h.irrefl _ a (by rw [←eq.mp e] at lt;exact lt))
  · exact False.elim (localAsymm h b a (sw j hj i hi ((praLtBridge _ _).mpr ji)) lt)

theorem localIndexRelabel {w q a : Q B} (ha : Valid (Packed.Rows.width w) q a)
    (ih : ∀ q' u,u<a→Valid (Packed.Rows.width w) q' u→relabelM u (indexWord w)=u) :
    relabelM a (indexWord w)=a := by
  obtain ⟨o,ho,va⟩:=positionView ha
  rcases openViewRange va with e|e|e|e|e|e
  · rw [openUnitView va e,relabelUnit]
  · obtain ⟨na,ta,p,hp,hv⟩:=openSumView va e
    have he:=ih _ _ ((praLtBridge _ _).mp (childBounds na).1) hv
    rcases ta with ea|ea
    · rw [relabelLeft na ea,he,←ea,mkAddressRec a na]
    · rw [relabelRight na ea,he,←ea,mkAddressRec a na]
  · obtain ⟨na,ta,⟨p,hp,hv⟩,⟨r,hr,hw⟩⟩:=openProductView va e
    have b:=childBounds na
    rw [relabelProduct na ta,ih _ _ ((praLtBridge _ _).mp b.2.1) hv,
      ih _ _ ((praLtBridge _ _).mp b.2.2) hw,←ta,mkBinaryRec a na]
  · rcases openExpView va e with ⟨rfl,_⟩|⟨na,ta,⟨p,hp,hv⟩,hw,_⟩
    · exact relabelExpNilExact _
    · have b:=childBounds na
      rw [relabelExpCons na ta,ih _ _ ((praLtBridge _ _).mp b.2.1) hv,
        ih _ _ ((praLtBridge _ _).mp b.2.2) hw,←ta,mkBinaryRec a na]
  · obtain ⟨na,ta,pa,⟨p,hp,hv⟩⟩:=openIndexedView va e
    rw [relabelIndexed na ta pa,ih _ _ ((praLtBridge _ _).mp (childBounds na).2.2) hv,←ta,mkBinaryRec a na]
  · obtain ⟨na,ta,pa,zz,lt⟩:=openAtomView va e
    have d : dbl (half (child0 a))=child0 a := by
      rcases parityHalves (child0 a) with ⟨_,h⟩|⟨h,_⟩
      · exact h.symm
      · exact False.elim (Equations.nz _ (h.symm.trans pa))
    rw [relabelAtom na ta pa zz,indexWordSlot ((praLtBridge _ _).mpr lt),d,←zz,←ta,mkBinaryRec a na]

def IndexRelabelBound (w n : Q B) := ∀ q a,a≤n→Valid (Packed.Rows.width w) q a→relabelM a (indexWord w)=a

theorem indexRelabelBoundSeen (w : Q B) : Predicate B (IndexRelabelBound w) := by
  apply allQ;apply allQ
  have h:=((root.next .nat).next .nat).next .nat
  let n:=((Term.here B base).old (s:=.nat)).old (s:=.nat)
  let q:=(Term.here B (ext .nat base)).old (s:=.nat)
  let a:=Term.here B (ext .nat (ext .nat base))
  exact Form.arr (seenLe a n) (Form.arr (openValidSeen h (widthVisible h (Term.fixed h w)) q a)
    (same (relabelVisible a (Term.fixed h (indexWord w))) a))

theorem indexRelabelBound (w n : Q B) : IndexRelabelBound w n := by
  apply strongQ (indexRelabelBoundSeen w) _ n
  intro m ih q a hm ha
  apply localIndexRelabel ha
  intro q' u lt hu
  exact ih u (lt_le_trans lt hm) q' u (le_refl _) hu

theorem indexRelabel {w q a : Q B} (ha : Valid (Packed.Rows.width w) q a) : relabelM a (indexWord w)=a :=
  indexRelabelBound w a q a (le_refl _) ha

#print axioms indexRelabel
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
