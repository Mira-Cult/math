import OpenTraversalFlatExt
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress

theorem extendMarkedChild {k : Nat} {s a : Shape} {m : MarkedValue} {t : Term}
    {n : Nat} {x : Address} (ht : MarkedRealizes t m) (hs : ShapeTraversal s m)
    (hc : ShapeChild s n a)
    (ih : ∀ w : List Nat,OpenGoodH k (pack w) → ∀ (u : Term) (z : MarkedValue),
      ShapeTraversal a z → MarkedRealizes u z → OpenExtend k w (code u) x.code)
    {w : List Nat} (hw : OpenGoodH k (pack w)) :
    ∃ ws p,Prefix w ws ∧ OpenGoodH k (pack ws) ∧ ChildH (code t) s.childArity n p ∧
      Nonempty (Entry ws (targetH (code t) p) x.code) := by
  obtain ⟨p,hp⟩:=markedCanonicalChildExists ht hs hc
  obtain ⟨u,path,z,ep,_,hr,hz,he⟩:=markedCanonicalChildCorrect ht hs hc hp
  have e : targetH (code t) p=code u := by unfold targetH;rw [←ep,checkStatusExact,hr];simp
  obtain ⟨ws,pre,hg,hentry⟩:=ih w hw u z hz he
  exact ⟨ws,p,pre,hg,hp,e.symm ▸ hentry⟩

theorem openExtendCoord {k : Nat} {v : Value} {s : Shape} (h : ShapeMeaning v s) :
    ∀ a, Coord k s a → ∀ w : List Nat,OpenGoodH k (pack w) → ∀ (t : Term) (m : MarkedValue),
      ShapeTraversal s m → MarkedRealizes t m → OpenExtend k w (code t) a.code := by
  induction h with
  | zero=>intro a ha;cases ha
  | atom=>
    intro a ha w hw t m hs ht
    cases ha with
    | atom i hi=>
      obtain ⟨o,ho⟩:=markedCanonicalTagExists ht hs
      have hk:=markedCanonicalTagCorrect ht hs ho
      apply openExtendRow _ _ o 0 0 0 0 hw ho
      refine .inr (.inr (.inr (.inr (.inr ⟨hk,?_,?_,?_,?_,?_⟩))))
      all_goals simp [tagH,Address.code,headH,tailH,payloadH,decoded,hi]
  | one=>
    intro a ha w hw t m hs ht
    cases ha
    obtain ⟨o,ho⟩:=markedCanonicalTagExists ht hs
    exact openExtendRow _ _ o 0 0 0 0 hw ho (.inl ⟨markedCanonicalTagCorrect ht hs ho,rfl⟩)
  | @add v u A B ha hb ia ib=>
    intro a had w hw t m hs ht
    obtain ⟨o,ho⟩:=markedCanonicalTagExists ht hs
    have hk:=markedCanonicalTagCorrect ht hs ho
    cases had with
    | @left _ _ a had=>
      obtain ⟨ws,p,pre,hg,hp,⟨e⟩⟩:=extendMarkedChild ht hs (.addLeft A B) (ia a had) hw
      obtain ⟨w',pr,hg',he⟩:=openExtendRow (code t) (Address.left a).code o e.index p 0 0 hg ho
        (.inr (.inl ⟨hk,by simp [Address.code],.inl ⟨by simp [tagH,Address.code,decoded],
          by simpa [Shape.childArity,payloadH,Address.code,decoded] using e.child hp⟩⟩))
      exact ⟨w',pre.trans pr,hg',he⟩
    | @right _ _ a had=>
      obtain ⟨ws,p,pre,hg,hp,⟨e⟩⟩:=extendMarkedChild ht hs (.addRight A B) (ib a had) hw
      obtain ⟨w',pr,hg',he⟩:=openExtendRow (code t) (Address.right a).code o e.index p 0 0 hg ho
        (.inr (.inl ⟨hk,by simp [Address.code],.inr ⟨by simp [tagH,Address.code,decoded],
          by simpa [Shape.childArity,payloadH,Address.code,decoded] using e.child hp⟩⟩))
      exact ⟨w',pre.trans pr,hg',he⟩
  | @product v u A B ha hb ia ib=>
    intro a had w hw t m hs ht
    obtain ⟨o,ho⟩:=markedCanonicalTagExists ht hs
    have hk:=markedCanonicalTagCorrect ht hs ho
    cases had with
    | @product _ _ a b hA hB=>
      obtain ⟨ws,p,pre,hg,hp,⟨e⟩⟩:=extendMarkedChild ht hs (.productRight A B) (ib a hA) hw
      obtain ⟨wt,p',pr,hg',hp',⟨e'⟩⟩:=extendMarkedChild ht hs (.productLeft A B) (ia b hB) hg
      let f:=e.lift pr
      obtain ⟨w',pr',hg'',he⟩:=openExtendRow (code t) (Address.product a b).code o f.index p e'.index p' hg' ho
        (.inr (.inr (.inl ⟨hk,by simp [Address.code],by simp [tagH,Address.code,decoded],
          by simpa [Shape.childArity,headH,payloadH,Address.code,decoded] using f.child hp,
          by simpa [Shape.childArity,tailH,payloadH,Address.code,decoded] using e'.child hp'⟩)))
      exact ⟨w',(pre.trans pr).trans pr',hg'',he⟩
  | @exp v A hm ih=>
    intro a ha
    cases ha with
    | @exp _ xs hvalid hpair=>
      induction xs with
      | nil=>
        intro w hw t m hs ht
        obtain ⟨o,ho⟩:=markedCanonicalTagExists ht hs
        obtain ⟨p,hp⟩:=markedCanonicalChildExists ht hs (.exp A)
        exact openExtendRow _ _ o 0 p 0 0 hw ho
          (.inr (.inr (.inr (.inl ⟨markedCanonicalTagCorrect ht hs ho,.inl ⟨rfl,hp⟩⟩))))
      | cons a as it=>
        intro w hw t m hs ht
        rw [List.pairwise_cons] at hpair
        obtain ⟨o,ho⟩:=markedCanonicalTagExists ht hs
        have hk:=markedCanonicalTagCorrect ht hs ho
        obtain ⟨ws,p,pre,hg,hp,⟨e⟩⟩:=extendMarkedChild ht hs (.exp A) (ih a (hvalid _ (by simp))) hw
        obtain ⟨wt,pr,hg',⟨e'⟩⟩:=it hpair.2 (fun x hx=>hvalid x (by simp [hx])) ws hg t m hs ht
        let f:=e.lift pr
        have et : ExpTailH (Address.exponent (a::as)).code := by
          cases as with
          | nil=>exact .inl (by simp [ExpTailH,tailH,payloadH,Address.exponent,Address.code,decoded])
          | cons b bs=>
            right
            simp only [Address.exponent,Address.code,tailH,payloadH,headH,tagH,Nat.add_sub_cancel,decoded,Nat.succ_ne_zero,true_and]
            have hnot:=hpair.1 b (by simp)
            refine ⟨by omega,?_⟩
            rcases coordTotal hm (hvalid a (by simp)) (hvalid b (by simp)) with rfl|h|h
            · exact .inl rfl
            · rw [hnot] at h; contradiction
            · right;rw [addressComparePRExact,h];decide
        obtain ⟨w',pr',hg'',he⟩:=openExtendRow (code t) (Address.exponent (a::as)).code o f.index p e'.index 0 hg' ho
          (.inr (.inr (.inr (.inl ⟨hk,.inr ⟨by intro h; have e := congrArg (fun x=>(decode (x-1)).1) h; simp [Address.exponent,Address.code,decoded] at e,
            by simp [Address.exponent,Address.code],by simp [tagH,Address.exponent,Address.code,decoded],
            by simpa [Shape.childArity,headH,payloadH,Address.exponent,Address.code,decoded] using f.child hp,
            by simpa [Shape.childArity,tailH,payloadH,Address.exponent,Address.code,decoded] using e'.tail,et⟩⟩))))
        exact ⟨w',(pre.trans pr).trans pr',hg'',he⟩
  | @indexed f v A runs meanings ih=>
    intro a ha w hw t m hs ht
    cases ha with
    | @indexed _ n a had=>
      obtain ⟨o,ho⟩:=markedCanonicalTagExists ht hs
      have hk:=markedCanonicalTagCorrect ht hs ho
      obtain ⟨ws,p,pre,hg,hp,⟨e⟩⟩:=extendMarkedChild ht hs (.indexed A n) (ih n a had) hw
      obtain ⟨w',pr,hg',he⟩:=openExtendRow (code t) (Address.indexed (2*n+1) a).code o e.index p 0 0 hg ho
        (.inr (.inr (.inr (.inr (.inl ⟨hk,by simp [Address.code],
          by simp [tagH,Address.code,decoded],by simp [headH,payloadH,Address.code,decoded],
          by have hdiv : (2*n+1)/2=n := by omega
             simpa [Shape.childArity,headH,tailH,payloadH,Address.code,decoded,hdiv] using e.child hp⟩)))))
      exact ⟨w',pre.trans pr,hg',he⟩

theorem openFlatReceiptComplete {k : Nat} {v : Value} {s : Shape}
    (h : ShapeMeaning v s) {a : Address} (ha : Coord k s a) {t : Term} {m : MarkedValue}
    (hs : ShapeTraversal s m) (ht : MarkedRealizes t m) :
    ∃ r,test openValidReceipt r (encode (code t) (encode k a.code))=1 := by
  have g : OpenGoodH k (pack []) := by intro i; simp [unpack_pack]
  obtain ⟨w,_,hg,⟨e⟩⟩:=openExtendCoord h a ha [] g t m hs ht
  refine ⟨encode (pack w) e.index,(openReceiptExact _ _ _ _).mpr ?_⟩
  unfold OpenReceiptH
  simp only [decoded,unpack_pack]
  exact ⟨e.bound,hg,e.source,e.address⟩

#print axioms openFlatReceiptComplete
end NativeLongAsk.OrderSemantic.OpenAggregate
