import OpenTraversalRelativeClosure
import NativeSyntaxModel

/-! One-roster monotone relabelling preserves the actual original
structural traversal comparison. Used to transport exponent-tail
ordering to the relative decorated carrier. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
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

theorem openUnitView {k q a v : Q B} (h : PositionView k q a v) (e : v=L 1) : a=Z := by
  cases h <;> simp only [litEq] at e <;> first | assumption | contradiction

theorem openSumView {k q a v : Q B} (h : PositionView k q a v) (e : v=L 2) :
    a≠Z∧(tag a=Z∨tag a=O)∧ChildAt k q (L 2) (tag a) (payload a) := by
  cases h <;> try (simp only [litEq] at e;contradiction)
  case sumLeft nz t hc=>exact ⟨nz,.inl t,t.symm ▸ hc⟩
  case sumRight nz t hc=>exact ⟨nz,.inr t,t.symm ▸ hc⟩

theorem openProductView {k q a v : Q B} (h : PositionView k q a v) (e : v=L 3) :
    a≠Z∧tag a=L 2∧ChildAt k q (L 2) O (child0 a)∧ChildAt k q (L 2) Z (child1 a) := by
  cases h <;> try (simp only [litEq] at e;contradiction)
  case product nz t hc hd=>exact ⟨nz,t,hc,hd⟩

theorem openExpView {k q a v : Q B} (h : PositionView k q a v) (e : v=L 4) :
    (a=expNil∧∃ p,Child q O Z p)∨
      (a≠Z∧tag a=L 4∧ChildAt k q O Z (child0 a)∧Valid k q (child1 a)∧ExpTailData a) := by
  cases h <;> try (simp only [litEq] at e;contradiction)
  case expNil hn hp=>exact .inl ⟨hn,hp⟩
  case expCons nz t hc hd ht=>exact .inr ⟨nz,t,hc,hd,ht⟩

theorem openIndexedView {k q a v : Q B} (h : PositionView k q a v) (e : v=L 5) :
    a≠Z∧tag a=L 5∧parity (child0 a)=O∧
      ChildAt k q (L 2) (half (child0 a)) (child1 a) := by
  cases h <;> try (simp only [litEq] at e;contradiction)
  case indexed nz t hp hc=>exact ⟨nz,t,hp,hc⟩

theorem openAtomView {k q a v : Q B} (h : PositionView k q a v) (e : v=L 6) :
    a≠Z∧tag a=L 5∧parity (child0 a)=Z∧child1 a=Z∧half (child0 a)<k := by
  cases h <;> try (simp only [litEq] at e;contradiction)
  case atom nz t hp zz lt=>exact ⟨nz,t,hp,zz,lt⟩

theorem openViewRange {k q a v : Q B} (h : PositionView k q a v) :
    v=L 1∨v=L 2∨v=L 3∨v=L 4∨v=L 5∨v=L 6 := by
  cases h <;> simp

theorem evenHalfLT {a b : Q B} (ha : parity a=Z) (hb : parity b=Z) (lt : a<b) :
    half a<half b := by
  rcases parityHalves a with ⟨_,ea⟩|⟨e,_⟩
  · rcases parityHalves b with ⟨_,eb⟩|⟨e,_⟩
    · apply not_le.mp
      intro he
      have h := (praLeBridge _ _).mpr he
      have hh : dbl (half b)≤ₚ dbl (half a) := by
        unfold dbl
        exact leTrans (leAddRight h _) (leAddLeft _ h)
      rw [←ea,←eb] at hh
      exact not_le.mpr lt ((praLeBridge _ _).mp hh)
    · exact False.elim (Equations.nz _ (e.symm.trans hb))
  · exact False.elim (Equations.nz _ (e.symm.trans ha))

def PresSub (w a b : Q B) := ∀ q u v,u<a→v<b→
  Valid (Packed.Rows.width w) q u→Valid (Packed.Rows.width w) q v→Less u v→
    relativeM bhComparePR (relabelM u w) (relabelM v w)≠Z

theorem presChild {w a b q arity i u v : Q B} (ih : PresSub w a b)
    (hu:u<a) (hv:v<b) (ha:ChildAt (Packed.Rows.width w) q arity i u)
    (hb:ChildAt (Packed.Rows.width w) q arity i v) (lt:Less u v) :
    relativeM bhComparePR (relabelM u w) (relabelM v w)≠Z := by
  obtain ⟨p,hp,ha⟩:=ha
  obtain ⟨r,hr,hb⟩:=hb
  rw [childUnique hr hp] at hb
  exact ih _ _ _ hu hv ha hb lt

theorem relabelExpNilExact (w : Q B) : relabelM expNil w=expNil :=
  relabelExpNil expNilNZ expNilTag

theorem localPreserve {w q a b : Q B} (hs : Sorted w) (ha : Valid (Packed.Rows.width w) q a)
    (hb : Valid (Packed.Rows.width w) q b) (lt : Less a b) (ih : PresSub w a b) :
    relativeM bhComparePR (relabelM a w) (relabelM b w)≠Z := by
  obtain ⟨o,ho,va⟩:=positionView ha
  have vb:=positionViewAt hb ho
  have ba:=childBounds (lessNonzero lt).1
  have bb:=childBounds (lessNonzero lt).2
  have lt0a := (praLtBridge _ _).mp ba.2.1
  have lt1a := (praLtBridge _ _).mp ba.2.2
  have lpa := (praLtBridge _ _).mp ba.1
  have lt0b := (praLtBridge _ _).mp bb.2.1
  have lt1b := (praLtBridge _ _).mp bb.2.2
  have lpb := (praLtBridge _ _).mp bb.1
  rcases openViewRange va with e|e|e|e|e|e
  · exact False.elim ((lessNonzero lt).1 (openUnitView va e))
  · obtain ⟨na,ta,ca⟩:=openSumView va e
    obtain ⟨nb,tb,cb⟩:=openSumView vb e
    rcases sumComparison lt ta tb with cross|⟨eq,lc⟩
    · rcases ta with ea|ea <;> rcases tb with eb|eb
      · exact False.elim ((not_le.mpr cross) (by rw [ea,eb];exact le_refl _))
      · rw [relabelLeft na ea,relabelRight nb eb,relativeSumCross]
        exact Equations.nz _
      · exact False.elim ((not_le.mpr cross) (by rw [ea,eb];exact (praLeBridge _ _).mp (leStep _)))
      · exact False.elim ((not_le.mpr cross) (by rw [ea,eb];exact le_refl _))
    · have c:=presChild ih lpa lpb (eq ▸ ca) cb lc
      rcases ta with ea|ea
      · rw [relabelLeft na ea,relabelLeft nb (eq.symm.trans ea),relativeLeft]
        exact c
      · rw [relabelRight na ea,relabelRight nb (eq.symm.trans ea),relativeRight]
        exact c
  · obtain ⟨na,ta,ca,da⟩:=openProductView va e
    obtain ⟨nb,tb,cb,db⟩:=openProductView vb e
    rw [relabelProduct na ta,relabelProduct nb tb,relativeBinary _ _ _ _ _ _ (Or.inl rfl)]
    rcases productComparison lt ta tb with h|⟨eq,h⟩
    · rw [ite_eq_right (presChild ih lt0a lt0b ca cb h)]
      exact Equations.nz _
    · by_cases z:relativeM bhComparePR (relabelM (child0 a) w) (relabelM (child0 b) w)=Z
      · rw [ite_eq_left z,ite_eq_left (congrArg (fun x=>relabelM x w) eq)]
        exact presChild ih lt1a lt1b da db h
      · rw [ite_eq_right z];exact Equations.nz _
  · rcases openExpView va e with ⟨rfl,_⟩|⟨na,ta,ca,da,_⟩
    · rcases openExpView vb e with ⟨rfl,_⟩|⟨nb,tb,cb,db,_⟩
      · exact False.elim (lessIrrefl _ lt)
      · rw [relabelExpNilExact,relabelExpCons nb tb]
        change relativeM bhComparePR (mkAddress (L 3) Z) _≠Z
        rw [relativeExpCross]
        exact Equations.nz _
    · rcases openExpView vb e with ⟨rfl,_⟩|⟨nb,tb,cb,db,_⟩
      · exact False.elim (expNilNoLess lt)
      · rw [relabelExpCons na ta,relabelExpCons nb tb,relativeBinary _ _ _ _ _ _ (Or.inr rfl)]
        rw [expDecode na ta,expDecode nb tb] at lt
        rcases expConsLess lt with h|⟨eq,h⟩
        · rw [ite_eq_right (presChild ih lt0a lt0b ca cb h)]
          exact Equations.nz _
        · by_cases z:relativeM bhComparePR (relabelM (child0 a) w) (relabelM (child0 b) w)=Z
          · rw [ite_eq_left z,ite_eq_left (congrArg (fun x=>relabelM x w) eq)]
            exact ih _ _ _ lt1a lt1b da db h
          · rw [ite_eq_right z];exact Equations.nz _
  · obtain ⟨na,ta,pa,ca⟩:=openIndexedView va e
    obtain ⟨nb,tb,pb,cb⟩:=openIndexedView vb e
    rw [relabelIndexed na ta pa,relabelIndexed nb tb pb,relativeOdd _ _ _ _ _ pa pb]
    rcases indexedComparison lt ta tb with h|⟨eq,h⟩
    · rw [ite_eq_right (fun e=>(not_le.mpr h) ((praLeBridge _ _).mp e))]
      exact Equations.nz _
    · rw [ite_eq_left ((praLeBridge _ _).mpr (eq ▸ le_refl _)),ite_eq_left eq]
      exact presChild ih lt1a lt1b (congrArg half eq ▸ ca) cb h
  · obtain ⟨na,ta,pa,za,la⟩:=openAtomView va e
    obtain ⟨nb,tb,pb,zb,lb⟩:=openAtomView vb e
    rw [relabelAtom na ta pa za,relabelAtom nb tb pb zb,relativeAtom]
    rcases indexedComparison lt ta tb with h|⟨_,h⟩
    · exact (lessNonzeroIff _ _).mpr (hs _ ((praLtBridge _ _).mpr la) _ ((praLtBridge _ _).mpr lb)
        ((praLtBridge _ _).mpr (evenHalfLT pa pb h)))
    · rw [za,zb] at h
      exact False.elim (lessIrrefl _ h)

def PresBound (w n : Q B) : Prop :=
  ∀ q a b,a≤n→b≤n→Valid (Packed.Rows.width w) q a→Valid (Packed.Rows.width w) q b→
    Less a b→relativeM bhComparePR (relabelM a w) (relabelM b w)≠Z

theorem presBoundVisible (w : Q B) : Predicate B (PresBound w) := by
  apply allQ
  apply allQ
  apply allQ
  have h:=(((root.next .nat).next .nat).next .nat).next .nat
  let n:=((Term.here B base).old (s:=.nat)).old (s:=.nat) |>.old (s:=.nat)
  let q:=((Term.here B (ext .nat base)).old (s:=.nat)).old (s:=.nat)
  let a:=(Term.here B (ext .nat (ext .nat base))).old (s:=.nat)
  let b:=Term.here B (ext .nat (ext .nat (ext .nat base)))
  have tw:=Term.fixed h w
  have k:=widthVisible h tw
  exact Form.arr (seenLe a n) (Form.arr (seenLe b n)
    (Form.arr (openValidSeen h k q a) (Form.arr (openValidSeen h k q b)
      (Form.arr (lessSeen h a b)
        (same (termPRA2 (relativeComparePR bhComparePR) (relabelVisible a tw) (relabelVisible b tw)) (Term.fixed h Z)).neg))))

theorem preserveBound (w : Q B) (hs : Sorted w) (n : Q B) : PresBound w n := by
  apply strongQ (presBoundVisible w) _ n
  intro m ih q a b hma hmb ha hb lt
  apply localPreserve hs ha hb lt
  intro q' u v hu hv hau hbv hlt
  by_cases uv:u≤v
  · exact ih v (lt_le_trans hv hmb) q' u v uv (le_refl _) hau hbv hlt
  · exact ih u (lt_le_trans hu hma) q' u v (le_refl _) (lt_le (not_le.mp uv)) hau hbv hlt

theorem preserveRename {w q a b : Q B} (hs : Sorted w) (ha : Valid (Packed.Rows.width w) q a)
    (hb : Valid (Packed.Rows.width w) q b) (lt : Less a b) :
    relativeM bhComparePR (relabelM a w) (relabelM b w)≠Z := by
  by_cases ab:a≤b
  · exact preserveBound w hs b q a b ab (le_refl _) ha hb lt
  · exact preserveBound w hs a q a b (le_refl _) (lt_le (not_le.mp ab)) ha hb lt

#print axioms preserveRename
#print axioms localPreserve
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
