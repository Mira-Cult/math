import OpenTraversalRelativeTrans
import FiniteOrderAnalysis.HenkinBHLinearity

/-! Actual source-relative admitted address trichotomy, proved
internally by source-visible numerical induction. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinBHLinearity
noncomputable section
variable {B : Base}
local notation "L" => Aperture.PRA.lit

theorem sourceNatTri (i j : Q B) : i<j∨i=j∨j<i := by
  by_cases h:i≤j
  · by_cases e:i=j
    · exact .inr (.inl e)
    · exact .inl (lt_of_le h e)
  · exact .inr (.inr (not_le.mp h))

def AtomTri (A : Q B→Prop) := ∀ a b,A a→A b→lessM a b=O∨a=b∨lessM b a=O
def RelativeTri (a b : Q B) := RelLess a b∨a=b∨RelLess b a

def TriSub (A : Q B→Prop) (a b : Q B) := ∀ q u v,u<a→v<b→
  RelPoint A q u→RelPoint A q v→RelativeTri u v

theorem childTri {A : Q B→Prop} {a b q arity i u v : Q B} (ih : TriSub A a b)
    (hu:u<a) (hv:v<b) (ha:RelChildAt A q arity i u) (hb:RelChildAt A q arity i v) :
    RelativeTri u v := by
  obtain ⟨p,hp,ha⟩:=ha
  obtain ⟨r,hr,hb⟩:=hb
  rw [childUnique hr hp] at hb
  exact ih _ _ _ hu hv ha hb

theorem relBinaryTri (t u v x y : Q B) (ht:t=L 2∨t=L 4)
    (h : RelativeTri u x) (k : u=x→RelativeTri v y) :
    RelativeTri (mkBinaryAddress t u v) (mkBinaryAddress t x y) := by
  rcases h with h|eq|h
  · exact .inl ((relBinaryLex _ _ _ _ _ ht).mpr (.inl h))
  · rcases k eq with k|e|k
    · exact .inl ((relBinaryLex _ _ _ _ _ ht).mpr (.inr ⟨eq,k⟩))
    · exact .inr (.inl (by rw [eq,e]))
    · exact .inr (.inr ((relBinaryLex _ _ _ _ _ ht).mpr (.inr ⟨eq.symm,k⟩)))
  · exact .inr (.inr ((relBinaryLex _ _ _ _ _ ht).mpr (.inl h)))

theorem sumTri (i j u v : Q B) (hi:i=Z∨i=O) (hj:j=Z∨j=O)
    (h : i=j→RelativeTri u v) : RelativeTri (mkAddress i u) (mkAddress j v) := by
  rcases sourceNatTri i j with lt|eq|lt
  · exact .inl ((sumLexBy _ _ _ _ hi hj).mpr (.inl lt))
  · rcases h eq with k|e|k
    · exact .inl ((sumLexBy _ _ _ _ hi hj).mpr (.inr ⟨eq,k⟩))
    · exact .inr (.inl (by rw [eq,e]))
    · exact .inr (.inr ((sumLexBy _ _ _ _ hj hi).mpr (.inr ⟨eq.symm,k⟩)))
  · exact .inr (.inr ((sumLexBy _ _ _ _ hj hi).mpr (.inl lt)))

theorem indexedTri (i j u v : Q B) (hi:parity i=O) (hj:parity j=O)
    (h : i=j→RelativeTri u v) : RelativeTri (mkBinaryAddress (L 5) i u) (mkBinaryAddress (L 5) j v) := by
  rcases sourceNatTri i j with lt|eq|lt
  · exact .inl ((relIndexLex _ _ _ _ hi hj).mpr (.inl lt))
  · rcases h eq with k|e|k
    · exact .inl ((relIndexLex _ _ _ _ hi hj).mpr (.inr ⟨eq,k⟩))
    · exact .inr (.inl (by rw [eq,e]))
    · exact .inr (.inr ((relIndexLex _ _ _ _ hj hi).mpr (.inr ⟨eq.symm,k⟩)))
  · exact .inr (.inr ((relIndexLex _ _ _ _ hj hi).mpr (.inl lt)))

theorem localRelTri {A : Q B→Prop} {q a b : Q B} (atr : AtomTri A)
    (ha : RelPoint A q a) (hb : RelPoint A q b) (ih : TriSub A a b) : RelativeTri a b := by
  obtain ⟨o,ho,va⟩:=relPointTag ha
  have vb := relPointView hb ho
  rcases relViewRange va with e|e|e|e|e|e
  · exact .inr (.inl ((relUnitView va e).trans (relUnitView vb e).symm))
  · obtain ⟨i,u,rfl,hi,hu⟩:=relSumData va e
    obtain ⟨j,v,rfl,hj,hv⟩:=relSumData vb e
    exact sumTri _ _ _ _ hi hj (fun eq=>childTri ih (mkPayloadLt _ _) (mkPayloadLt _ _) (eq ▸ hu) hv)
  · obtain ⟨u,v,rfl,hu,hv⟩:=relProductView va e
    obtain ⟨x,y,rfl,hx,hy⟩:=relProductView vb e
    exact relBinaryTri _ _ _ _ _ (.inl rfl)
      (childTri ih (mkBinaryLt0 _ _ _) (mkBinaryLt0 _ _ _) hu hx)
      (fun _=>childTri ih (mkBinaryLt1 _ _ _) (mkBinaryLt1 _ _ _) hv hy)
  · rcases relExpView va e with ⟨rfl,_⟩|⟨u,v,rfl,hu,hv⟩
    · rcases relExpView vb e with ⟨rfl,_⟩|⟨x,y,rfl,hx,hy⟩
      · exact .inr (.inl rfl)
      · exact .inl (relativeExpNilCross _ _)
    · rcases relExpView vb e with ⟨rfl,_⟩|⟨x,y,rfl,hx,hy⟩
      · exact .inr (.inr (relativeExpNilCross _ _))
      · exact relBinaryTri _ _ _ _ _ (.inr rfl)
          (childTri ih (mkBinaryLt0 _ _ _) (mkBinaryLt0 _ _ _) hu hx)
          (fun _=>ih _ _ _ (mkBinaryLt1 _ _ _) (mkBinaryLt1 _ _ _) hv hy)
  · obtain ⟨i,u,rfl,hi,hu⟩:=relIndexedView va e
    obtain ⟨j,v,rfl,hj,hv⟩:=relIndexedView vb e
    exact indexedTri _ _ _ _ hi hj (fun eq=>childTri ih (mkBinaryLt1 _ _ _) (mkBinaryLt1 _ _ _) (congrArg half eq ▸ hu) hv)
  · obtain ⟨x,rfl,hx⟩:=relAtomView va e
    obtain ⟨y,rfl,hy⟩:=relAtomView vb e
    rcases atr x y hx hy with lt|eq|lt
    · apply Or.inl;unfold RelLess;rw [relativeAtom];exact (lessNonzeroIff _ _).mpr lt
    · exact .inr (.inl (by rw [eq]))
    · apply Or.inr;apply Or.inr;unfold RelLess;rw [relativeAtom];exact (lessNonzeroIff _ _).mpr lt

def RelTriBound (A : Q B→Prop) (n : Q B) := ∀ q a b,a≤n→b≤n→RelPoint A q a→RelPoint A q b→RelativeTri a b

theorem relTriBoundVisible {A : Q B→Prop} (av : UnaryVisible B A) : Predicate B (RelTriBound A) := by
  apply allQ
  apply allQ
  apply allQ
  have h:=(((root.next .nat).next .nat).next .nat).next .nat
  let n:=((Term.here B base).old (s:=.nat)).old (s:=.nat) |>.old (s:=.nat)
  let q:=((Term.here B (ext .nat base)).old (s:=.nat)).old (s:=.nat)
  let a:=(Term.here B (ext .nat (ext .nat base))).old (s:=.nat)
  let b:=Term.here B (ext .nat (ext .nat (ext .nat base)))
  let rs := (same (termPRA2 (relativeComparePR bhComparePR) a b) (Term.fixed h Z)).neg
  let sr := (same (termPRA2 (relativeComparePR bhComparePR) b a) (Term.fixed h Z)).neg
  exact Form.arr (seenLe a n) (Form.arr (seenLe b n) (Form.arr (relPointVisible av h q a)
    (Form.arr (relPointVisible av h q b) (Form.disj rs (Form.disj (same a b) sr)))))

theorem relTriBound {A : Q B→Prop} (av : UnaryVisible B A) (atr : AtomTri A) (n : Q B) : RelTriBound A n := by
  apply strongQ (relTriBoundVisible av) _ n
  intro m ih q a b hma hmb ha hb
  apply localRelTri atr ha hb
  intro q' u v hu hv hau hbv
  by_cases uv:u≤v
  · exact ih v (lt_le_trans hv hmb) q' u v uv (le_refl _) hau hbv
  · exact ih u (lt_le_trans hu hma) q' u v (le_refl _) (lt_le (not_le.mp uv)) hau hbv

theorem relTri {A : Q B→Prop} (av : UnaryVisible B A) (atr : AtomTri A)
    {q a b : Q B} (ha : RelPoint A q a) (hb : RelPoint A q b) : RelativeTri a b := by
  by_cases ab:a≤b
  · exact relTriBound av atr b q a b ab (le_refl _) ha hb
  · exact relTriBound av atr a q a b (le_refl _) (lt_le (not_le.mp ab)) ha hb

#print axioms relTri
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
