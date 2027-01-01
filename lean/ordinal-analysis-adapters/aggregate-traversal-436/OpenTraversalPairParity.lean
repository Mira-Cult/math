import OpenTraversalPairRules

/-! The literal ordinary comparator on paired occurrence-rank
relabelings is equivalent to the independently defined relative
comparator on actual atom values, on every accepted open receipt. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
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

def PairAt (w z r s a b : Q B) : Prop :=
  PairEqv (relabelM a r) (relabelM b s) (relabelM a w) (relabelM b z)

def PairSub (w z r s a b : Q B) := ∀ q u v,u<a→v<b→
  Valid (Packed.Rows.width w) q u→Valid (Packed.Rows.width z) q v→PairAt w z r s u v

theorem pairChild {w z r s a b q arity i u v : Q B} (ih : PairSub w z r s a b)
    (hu:u<a) (hv:v<b) (ha:ChildAt (Packed.Rows.width w) q arity i u)
    (hb:ChildAt (Packed.Rows.width z) q arity i v) : PairAt w z r s u v := by
  obtain ⟨p,hp,ha⟩:=ha
  obtain ⟨t,ht,hb⟩:=hb
  rw [childUnique ht hp] at hb
  exact ih _ _ _ hu hv ha hb

theorem localPair {w z r s q a b : Q B} (hr : PairRanks w z r s)
    (ha : Valid (Packed.Rows.width w) q a) (hb : Valid (Packed.Rows.width z) q b)
    (ih : PairSub w z r s a b) : PairAt w z r s a b := by
  obtain ⟨o,ho,va⟩:=positionView ha
  have vb := positionViewAt hb ho
  unfold PairAt
  rcases openViewRange va with e|e|e|e|e|e
  · rw [openUnitView va e,openUnitView vb e,relabelUnit,relabelUnit,relabelUnit,relabelUnit]
    exact pairUnit
  · obtain ⟨na,ta,ca⟩:=openSumView va e
    obtain ⟨nb,tb,cb⟩:=openSumView vb e
    have ba := (praLtBridge _ _).mp (childBounds na).1
    have bb := (praLtBridge _ _).mp (childBounds nb).1
    rcases ta with ea|ea <;> rcases tb with eb|eb
    · rw [relabelLeft na ea,relabelLeft nb eb,relabelLeft na ea,relabelLeft nb eb]
      exact pairLeft (pairChild ih ba bb (ea ▸ ca) (eb ▸ cb))
    · rw [relabelLeft na ea,relabelRight nb eb,relabelLeft na ea,relabelRight nb eb]
      exact pairCross _ _ _ _
    · rw [relabelRight na ea,relabelLeft nb eb,relabelRight na ea,relabelLeft nb eb]
      exact pairReverseCross _ _ _ _
    · rw [relabelRight na ea,relabelRight nb eb,relabelRight na ea,relabelRight nb eb]
      exact pairRight (pairChild ih ba bb (ea ▸ ca) (eb ▸ cb))
  · obtain ⟨na,ta,ca,da⟩:=openProductView va e
    obtain ⟨nb,tb,cb,db⟩:=openProductView vb e
    have ba:=childBounds na
    have bb:=childBounds nb
    rw [relabelProduct na ta,relabelProduct nb tb,relabelProduct na ta,relabelProduct nb tb]
    exact pairBinary (.inl rfl)
      (pairChild ih ((praLtBridge _ _).mp ba.2.1) ((praLtBridge _ _).mp bb.2.1) ca cb)
      (pairChild ih ((praLtBridge _ _).mp ba.2.2) ((praLtBridge _ _).mp bb.2.2) da db)
  · rcases openExpView va e with ⟨rfl,_⟩|⟨na,ta,ca,da,_⟩
    · rcases openExpView vb e with ⟨rfl,_⟩|⟨nb,tb,cb,db,_⟩
      · rw [relabelExpNilExact,relabelExpNilExact,relabelExpNilExact,relabelExpNilExact]
        exact pairExpNil
      · rw [relabelExpNilExact,relabelExpCons nb tb,relabelExpNilExact,relabelExpCons nb tb]
        exact pairExpCross _ _ _ _
    · rcases openExpView vb e with ⟨rfl,_⟩|⟨nb,tb,cb,db,_⟩
      · rw [relabelExpCons na ta,relabelExpNilExact,relabelExpCons na ta,relabelExpNilExact]
        exact pairExpReverse _ _ _ _
      · have ba:=childBounds na
        have bb:=childBounds nb
        rw [relabelExpCons na ta,relabelExpCons nb tb,relabelExpCons na ta,relabelExpCons nb tb]
        exact pairBinary (.inr rfl)
          (pairChild ih ((praLtBridge _ _).mp ba.2.1) ((praLtBridge _ _).mp bb.2.1) ca cb)
          (ih _ _ _ ((praLtBridge _ _).mp ba.2.2) ((praLtBridge _ _).mp bb.2.2) da db)
  · obtain ⟨na,ta,pa,ca⟩:=openIndexedView va e
    obtain ⟨nb,tb,pb,cb⟩:=openIndexedView vb e
    have ba := (praLtBridge _ _).mp (childBounds na).2.2
    have bb := (praLtBridge _ _).mp (childBounds nb).2.2
    rw [relabelIndexed na ta pa,relabelIndexed nb tb pb,relabelIndexed na ta pa,relabelIndexed nb tb pb]
    exact pairIndexed _ _ _ _ _ _ pa pb (fun eq=>pairChild ih ba bb (congrArg half eq ▸ ca) cb)
  · obtain ⟨na,ta,pa,za,la⟩:=openAtomView va e
    obtain ⟨nb,tb,pb,zb,lb⟩:=openAtomView vb e
    rw [relabelAtom na ta pa za,relabelAtom nb tb pb zb,relabelAtom na ta pa za,relabelAtom nb tb pb zb]
    have h := hr _ ((praLtBridge _ _).mpr la) _ ((praLtBridge _ _).mpr lb)
    exact pairAtom h.1 h.2

def PairBound (w z r s n : Q B) : Prop := ∀ q a b,a≤n→b≤n→
  Valid (Packed.Rows.width w) q a→Valid (Packed.Rows.width z) q b→PairAt w z r s a b

theorem pairBoundVisible (w z r s : Q B) : Predicate B (PairBound w z r s) := by
  apply allQ
  apply allQ
  apply allQ
  have h:=(((root.next .nat).next .nat).next .nat).next .nat
  let n:=((Term.here B base).old (s:=.nat)).old (s:=.nat) |>.old (s:=.nat)
  let q:=((Term.here B (ext .nat base)).old (s:=.nat)).old (s:=.nat)
  let a:=(Term.here B (ext .nat (ext .nat base))).old (s:=.nat)
  let b:=Term.here B (ext .nat (ext .nat (ext .nat base)))
  let aw:=relabelVisible a (Term.fixed h w)
  let bz:=relabelVisible b (Term.fixed h z)
  let ar:=relabelVisible a (Term.fixed h r)
  let bs:=relabelVisible b (Term.fixed h s)
  apply Form.arr (seenLe a n)
  apply Form.arr (seenLe b n)
  apply Form.arr (openValidSeen h (widthVisible h (Term.fixed h w)) q a)
  apply Form.arr (openValidSeen h (widthVisible h (Term.fixed h z)) q b)
  unfold PairAt PairEqv
  apply Form.conj
  · exact (Form.conj (Form.arr (same ar bs) (same aw bz)) (Form.arr (same aw bz) (same ar bs))).iffOf
      fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  · let p := lessSeen h ar bs
    let q := (same (termPRA2 (relativeComparePR bhComparePR) aw bz) (Term.fixed h Z)).neg
    exact (Form.conj (Form.arr p q) (Form.arr q p)).iffOf fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem pairBound (w z r s : Q B) (hr : PairRanks w z r s) (n : Q B) : PairBound w z r s n := by
  apply strongQ (pairBoundVisible w z r s) _ n
  intro m ih q a b hma hmb ha hb
  apply localPair hr ha hb
  intro q' u v hu hv hau hbv
  by_cases uv:u≤v
  · exact ih v (lt_le_trans hv hmb) q' u v uv (le_refl _) hau hbv
  · exact ih u (lt_le_trans hu hma) q' u v (le_refl _) (lt_le (not_le.mp uv)) hau hbv

theorem pairParity {w z r s q a b : Q B} (hr : PairRanks w z r s)
    (ha : Valid (Packed.Rows.width w) q a)
    (hb : Valid (Packed.Rows.width z) q b) : PairAt w z r s a b := by
  by_cases ab:a≤b
  · exact pairBound w z r s hr b q a b ab (le_refl _) ha hb
  · exact pairBound w z r s hr a q a b (le_refl _) (lt_le (not_le.mp ab)) ha hb

#print axioms pairParity
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
