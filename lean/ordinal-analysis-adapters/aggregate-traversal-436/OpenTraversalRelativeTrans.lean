import OpenTraversalRelativeOrder

/-! Relative structural transitivity follows from atomic transitivity
and smaller actual constructor fields. All source terms remain
numerically coded; the internal induction uses source comprehension. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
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

def AtomTrans (A : Q B→Prop) :=
  ∀ a b c,A a→A b→A c→lessM a b=O→lessM b c=O→lessM a c=O

def AtomIrrefl (A : Q B→Prop) := ∀ a,A a→lessM a a≠O

def TransSub (A : Q B→Prop) (a b c : Q B) :=
  ∀ q x y z,x<a→y<b→z<c→RelPoint A q x→RelPoint A q y→RelPoint A q z→
    RelLess x y→RelLess y z→RelLess x z

theorem childTrans {A : Q B→Prop} {a b c q arity i x y z : Q B}
    (ih : TransSub A a b c) (lx:x<a) (ly:y<b) (lz:z<c)
    (ha : RelChildAt A q arity i x) (hb : RelChildAt A q arity i y)
    (hc : RelChildAt A q arity i z) :
    RelLess x y→RelLess y z→RelLess x z := by
  obtain ⟨p,hp,ha⟩:=ha
  obtain ⟨r,hr,hb⟩:=hb
  obtain ⟨s,hs,hc⟩:=hc
  rw [childUnique hr hp] at hb
  rw [childUnique hs hp] at hc
  exact ih _ _ _ _ lx ly lz ha hb hc

theorem mkPayloadLt (t a : Q B) : a<mkAddress t a := by
  have h:=childBounds (mkAddressNonzero t a)
  rw [mkAddressPayload] at h
  exact (praLtBridge _ _).mp h.1

theorem mkBinaryLt0 (t a b : Q B) : a<mkBinaryAddress t a b := by
  have h:=childBounds (mkAddressNonzero t (pairN a b))
  change a<mkAddress t (pairN a b)
  have e:=h.2.1
  change child0 (mkBinaryAddress t a b)<ₚ mkBinaryAddress t a b at e
  rw [mkBinaryLeft] at e
  exact (praLtBridge _ _).mp e

theorem mkBinaryLt1 (t a b : Q B) : b<mkBinaryAddress t a b := by
  have h:=childBounds (mkAddressNonzero t (pairN a b))
  change b<mkAddress t (pairN a b)
  have e:=h.2.2
  change child1 (mkBinaryAddress t a b)<ₚ mkBinaryAddress t a b at e
  rw [mkBinaryRight] at e
  exact (praLtBridge _ _).mp e

theorem relLexTrans {a b c d e f : Q B}
    (h : RelLex a b c d) (k : RelLex c d e f)
    (ta : RelLess a c→RelLess c e→RelLess a e)
    (tb : RelLess b d→RelLess d f→RelLess b f) :
    RelLex a b e f := by
  rcases h with h|⟨h,h'⟩ <;> rcases k with k|⟨k,k'⟩
  · exact .inl (ta h k)
  · exact .inl (k ▸ h)
  · exact .inl (h.symm ▸ k)
  · exact .inr ⟨h.trans k,tb h' k'⟩

theorem relSumData {A : Q B→Prop} {q a k : Q B} (h : RelView A q a k) (e:k=L 2) :
    ∃ i u,a=mkAddress i u∧(i=Z∨i=O)∧RelChildAt A q (L 2) i u := by
  rcases relSumView h e with ⟨u,he,hu⟩|⟨u,he,hu⟩
  · exact ⟨Z,u,he,.inl rfl,hu⟩
  · exact ⟨O,u,he,.inr rfl,hu⟩

theorem sumLexBy (i j a b : Q B) (hi:i=Z∨i=O) (hj:j=Z∨j=O) :
    RelLess (mkAddress i a) (mkAddress j b) ↔ i<j∨(i=j∧RelLess a b) := by
  rw [relativeSumLex _ _ ⟨i,a,rfl,hi⟩ ⟨j,b,rfl,hj⟩,mkAddressTag,mkAddressTag,mkAddressPayload,mkAddressPayload]

theorem localRelTrans {A : Q B→Prop} {q a b c : Q B} (atr : AtomTrans A)
    (ha : RelPoint A q a) (hb : RelPoint A q b) (hc : RelPoint A q c)
    (ab:RelLess a b) (bc:RelLess b c) (ih:TransSub A a b c) : RelLess a c := by
  obtain ⟨o,ho,va⟩:=relPointTag ha
  have vb:=relPointView hb ho
  have vc:=relPointView hc ho
  rcases relViewRange va with k|k|k|k|k|k
  · rw [relUnitView va k] at ab
    exact False.elim (ab (relativeUnit _ _).1)
  · obtain ⟨i,u,rfl,hi,hu⟩:=relSumData va k
    obtain ⟨j,v,rfl,hj,hv⟩:=relSumData vb k
    obtain ⟨m,w,rfl,hm,hw⟩:=relSumData vc k
    rw [sumLexBy _ _ _ _ hi hj] at ab
    rw [sumLexBy _ _ _ _ hj hm] at bc
    rw [sumLexBy _ _ _ _ hi hm]
    rcases ab with ab|⟨ab,h⟩ <;> rcases bc with bc|⟨bc,k⟩
    · exact .inl (lt_trans ab bc)
    · exact .inl (bc ▸ ab)
    · exact .inl (ab.symm ▸ bc)
    · subst j;subst m
      exact .inr ⟨rfl,childTrans ih (mkPayloadLt _ _) (mkPayloadLt _ _) (mkPayloadLt _ _) hu hv hw h k⟩
  · obtain ⟨u,v,rfl,hu,hv⟩:=relProductView va k
    obtain ⟨x,y,rfl,hx,hy⟩:=relProductView vb k
    obtain ⟨z,w,rfl,hz,hw⟩:=relProductView vc k
    rw [relBinaryLex _ _ _ _ _ (Or.inl rfl)] at ab bc ⊢
    exact relLexTrans ab bc
      (childTrans ih (mkBinaryLt0 _ _ _) (mkBinaryLt0 _ _ _) (mkBinaryLt0 _ _ _) hu hx hz)
      (childTrans ih (mkBinaryLt1 _ _ _) (mkBinaryLt1 _ _ _) (mkBinaryLt1 _ _ _) hv hy hw)
  · obtain bnil|⟨x,y,rfl,hx,hy⟩:=relExpView vb k
    · exact False.elim (relativeExpNilRight a ((relExpView va k).imp And.left (fun ⟨u,v,h,_,_⟩=>⟨u,v,h⟩)) (bnil.1 ▸ ab))
    have bb : ∃ u v,mkBinaryAddress (L 4) x y=mkBinaryAddress (L 4) u v := ⟨x,y,rfl⟩
    obtain cnil|⟨z,w,rfl,hz,hw⟩:=relExpView vc k
    · exact False.elim (relativeExpNilRight _ (.inr bb) (cnil.1 ▸ bc))
    obtain anil|⟨u,v,rfl,hu,hv⟩:=relExpView va k
    · rw [anil.1];exact relativeExpNilCross _ _
    rw [relBinaryLex _ _ _ _ _ (Or.inr rfl)] at ab bc ⊢
    exact relLexTrans ab bc
      (childTrans ih (mkBinaryLt0 _ _ _) (mkBinaryLt0 _ _ _) (mkBinaryLt0 _ _ _) hu hx hz)
      (ih _ _ _ _ (mkBinaryLt1 _ _ _) (mkBinaryLt1 _ _ _) (mkBinaryLt1 _ _ _) hv hy hw)
  · obtain ⟨i,u,rfl,hi,hu⟩:=relIndexedView va k
    obtain ⟨j,v,rfl,hj,hv⟩:=relIndexedView vb k
    obtain ⟨m,w,rfl,hm,hw⟩:=relIndexedView vc k
    rw [relIndexLex _ _ _ _ hi hj] at ab
    rw [relIndexLex _ _ _ _ hj hm] at bc
    rw [relIndexLex _ _ _ _ hi hm]
    rcases ab with ab|⟨ab,h⟩ <;> rcases bc with bc|⟨bc,k⟩
    · exact .inl (lt_trans ab bc)
    · exact .inl (bc ▸ ab)
    · exact .inl (ab.symm ▸ bc)
    · subst j;subst m
      exact .inr ⟨rfl,childTrans ih (mkBinaryLt1 _ _ _) (mkBinaryLt1 _ _ _) (mkBinaryLt1 _ _ _) hu hv hw h k⟩
  · obtain ⟨x,rfl,hx⟩:=relAtomView va k
    obtain ⟨y,rfl,hy⟩:=relAtomView vb k
    obtain ⟨z,rfl,hz⟩:=relAtomView vc k
    unfold RelLess at ab bc ⊢
    rw [relativeAtom] at ab bc ⊢
    exact (lessNonzeroIff _ _).mpr (atr x y z hx hy hz ((lessNonzeroIff _ _).mp ab) ((lessNonzeroIff _ _).mp bc))

def RelTransBound (A : Q B→Prop) (n : Q B) : Prop :=
  ∀ q a b c,a≤n→b≤n→c≤n→RelFamily A q a b→RelFamily A q b c→RelFamily A q a c

theorem relTransBoundVisible {A : Q B→Prop} (av : UnaryVisible B A) :
    Predicate B (RelTransBound A) := by
  apply allQ
  apply allQ
  apply allQ
  apply allQ
  have h:=((((root.next .nat).next .nat).next .nat).next .nat).next .nat
  let n:=(((Term.here B base).old (s:=.nat)).old (s:=.nat)).old (s:=.nat) |>.old (s:=.nat)
  let q:=((Term.here B (ext .nat base)).old (s:=.nat)).old (s:=.nat) |>.old (s:=.nat)
  let a:=((Term.here B (ext .nat (ext .nat base))).old (s:=.nat)).old (s:=.nat)
  let b:=(Term.here B (ext .nat (ext .nat (ext .nat base)))).old (s:=.nat)
  let c:=Term.here B (ext .nat (ext .nat (ext .nat (ext .nat base))))
  exact Form.arr (seenLe a n) (Form.arr (seenLe b n) (Form.arr (seenLe c n)
    (Form.arr (relFamilyVisible av h q a b) (Form.arr (relFamilyVisible av h q b c) (relFamilyVisible av h q a c)))))

theorem relTransBound {A : Q B→Prop} (av : UnaryVisible B A) (atr : AtomTrans A) (n : Q B) :
    RelTransBound A n := by
  apply strongQ (relTransBoundVisible av) _ n
  intro m ih q a b c ha hb hc ab bc
  refine ⟨ab.1,bc.2.1,localRelTrans atr ab.1 ab.2.1 bc.2.1 ab.2.2 bc.2.2 ?_⟩
  intro q' u v w lu lv lw hu hv hw h k
  obtain ⟨d,du,dv,dw,hd⟩:=maxTriple u v w
  have lt : d<m := by
    rcases hd with rfl|rfl|rfl
    · exact lt_le_trans lu ha
    · exact lt_le_trans lv hb
    · exact lt_le_trans lw hc
  exact (ih d lt q' u v w du dv dw ⟨hu,hv,h⟩ ⟨hv,hw,k⟩).2.2

theorem relTrans {A : Q B→Prop} (av : UnaryVisible B A) (atr : AtomTrans A)
    {q a b c : Q B} (ab:RelFamily A q a b) (bc:RelFamily A q b c) : RelFamily A q a c := by
  obtain ⟨d,da,db,dc,_⟩:=maxTriple a b c
  exact relTransBound av atr d q a b c da db dc ab bc

def IrreflSub (A : Q B→Prop) (a : Q B) := ∀ q u,u<a→RelPoint A q u→¬RelLess u u

theorem childIrrefl {A : Q B→Prop} {a q arity i u : Q B} (ih : IrreflSub A a)
    (lt:u<a) (h:RelChildAt A q arity i u) : ¬RelLess u u := by
  obtain ⟨p,_,h⟩:=h
  exact ih _ _ lt h

theorem localRelIrrefl {A : Q B→Prop} {q a : Q B} (air : AtomIrrefl A)
    (ha : RelPoint A q a) (ih : IrreflSub A a) : ¬RelLess a a := by
  obtain ⟨o,ho,va⟩:=relPointTag ha
  intro h
  rcases relViewRange va with e|e|e|e|e|e
  · rw [relUnitView va e] at h
    exact h (relativeUnit _ _).1
  · obtain ⟨i,u,rfl,hi,hu⟩:=relSumData va e
    rw [sumLexBy _ _ _ _ hi hi] at h
    exact h.elim (fun lt=>not_le.mpr lt (le_refl _)) (fun h=>childIrrefl ih (mkPayloadLt _ _) hu h.2)
  · obtain ⟨u,v,rfl,hu,hv⟩:=relProductView va e
    rw [relBinaryLex _ _ _ _ _ (.inl rfl)] at h
    exact h.elim (childIrrefl ih (mkBinaryLt0 _ _ _) hu) (fun h=>childIrrefl ih (mkBinaryLt1 _ _ _) hv h.2)
  · rcases relExpView va e with ⟨rfl,_⟩|⟨u,v,rfl,hu,hv⟩
    · exact relativeExpNilRight _ (.inl rfl) h
    · rw [relBinaryLex _ _ _ _ _ (.inr rfl)] at h
      exact h.elim (childIrrefl ih (mkBinaryLt0 _ _ _) hu) (fun h=>ih _ _ (mkBinaryLt1 _ _ _) hv h.2)
  · obtain ⟨i,u,rfl,hi,hu⟩:=relIndexedView va e
    rw [relIndexLex _ _ _ _ hi hi] at h
    exact h.elim (fun lt=>not_le.mpr lt (le_refl _)) (fun h=>childIrrefl ih (mkBinaryLt1 _ _ _) hu h.2)
  · obtain ⟨x,rfl,hx⟩:=relAtomView va e
    unfold RelLess at h
    rw [relativeAtom] at h
    exact air x hx ((lessNonzeroIff _ _).mp h)

def RelIrreflBound (A : Q B→Prop) (n : Q B) : Prop := ∀ q a,a≤n→RelPoint A q a→¬RelLess a a

theorem relIrreflBoundVisible {A : Q B→Prop} (av : UnaryVisible B A) :
    Predicate B (RelIrreflBound A) := by
  apply allQ
  apply allQ
  have h:=((root.next .nat).next .nat).next .nat
  let n:=((Term.here B base).old (s:=.nat)).old (s:=.nat)
  let q:=(Term.here B (ext .nat base)).old (s:=.nat)
  let a:=Term.here B (ext .nat (ext .nat base))
  exact Form.arr (seenLe a n) (Form.arr (relPointVisible av h q a)
    (same (termPRA2 (relativeComparePR bhComparePR) a a) (Term.fixed h Z)).neg.neg)

theorem relIrreflBound {A : Q B→Prop} (av : UnaryVisible B A) (air : AtomIrrefl A) (n : Q B) :
    RelIrreflBound A n := by
  apply strongQ (relIrreflBoundVisible av) _ n
  intro m ih q a ha hv
  apply localRelIrrefl air hv
  intro q' u lt hu
  exact ih u (lt_le_trans lt ha) q' u (le_refl _) hu

theorem relIrrefl {A : Q B→Prop} (av : UnaryVisible B A) (air : AtomIrrefl A)
    {q a : Q B} (h : RelPoint A q a) : ¬RelLess a a :=
  relIrreflBound av air a q a (le_refl _) h

theorem relAsymm {A : Q B→Prop} (av : UnaryVisible B A) (atr : AtomTrans A) (air : AtomIrrefl A)
    {q a b : Q B} (ab:RelFamily A q a b) (ba:RelFamily A q b a) : False :=
  relIrrefl av air ab.1 (relTrans av atr ab ba).2.2

#print axioms relTrans
#print axioms relIrrefl
#print axioms relAsymm
#print axioms localRelTrans
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
