import OpenTraversalFlatComplete
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress

theorem coordIrrefl {v : Value} {s : Shape} (h : ShapeMeaning v s) {k : Nat} {a : Address}
    (ha : Coord k s a) : Address.before a a=false := by
  obtain ⟨R,_⟩:=ShapeMeaning.functorRep.{0} h k
  obtain ⟨x,hx⟩:=R.complete a ((ShapeMeaning.coordExact h k a).mp ha)
  cases e : Address.before a a with
  | false=>rfl
  | true=>
    rw [←hx] at e
    exact False.elim ((s.functor.obj (RelationalOrder.finite k)).irrefl _ ((R.exact _ _).mp e))

theorem coordNonincRev {v : Value} {s : Shape} (h : ShapeMeaning v s) {k : Nat} {a b : Address}
    (ha : Coord k s a) (hb : Coord k s b) (hr : b=a∨Address.before b a=true) :
    Address.before a b=false := by
  cases e : Address.before a b with
  | false=>rfl
  | true=>
    rcases hr with rfl|hr
    · rw [coordIrrefl h ha] at e;contradiction
    · have t:=coordTrans h ha hb ha e hr
      rw [coordIrrefl h ha] at t;contradiction

theorem coordNonincExtend {v : Value} {s : Shape} (h : ShapeMeaning v s) {k : Nat} {a b c : Address}
    (ha : Coord k s a) (hb : Coord k s b) (hc : Coord k s c)
    (hab : Address.before a b=false) (hbc : Address.before b c=false) :
    Address.before a c=false := by
  cases e : Address.before a c with
  | false=>rfl
  | true=>
    rcases coordTotal h ha hb with rfl|ht|ht
    · rw [hbc] at e;contradiction
    · rw [hab] at ht;contradiction
    · have t:=coordTrans h hb ha hc ht e
      rw [hbc] at t;contradiction

theorem openRowSound (l w : Nat) (hg : OpenGoodH l w) (i : Nat) (hi : i<(unpack w).length) :
    ∀ v A,ShapeMeaning v A → ∀ (t : Term) (m : MarkedValue),ShapeTraversal A m→MarkedRealizes t m→
      qH (rowH i w)=code t →
      ∃ a : Address,Coord l A a ∧ a.code=aH (rowH i w) := by
  induction i using Nat.strongRecOn with
  | ind i ih=>
    intro v A hm t m hs ht hq
    let r:=rowH i w
    let a:=aH r
    let o:=oH r
    let j:=i0H r
    let p:=p0H r
    let k:=i1H r
    let s:=p1H r
    have hrow:=hg i hi
    change test openCanonicalTag o (qH r)=1 ∧ OpenRowBody l w i (qH r) a o j p k s at hrow
    obtain ⟨ho,hcases⟩:=hrow
    rw [hq] at ho
    unfold OpenRowBody at hcases
    dsimp only at hcases
    have childRun : ∀ u U,ShapeMeaning u U → ∀ n j p addr,
      ShapeChild A n U→ChildDataH w i (qH r) j p A.childArity n addr →
      ∃ b,Coord l U b ∧ b.code=addr := by
      intro u U hU n j p addr hc hd
      have hd':=hd
      rw [hq] at hd'
      obtain ⟨z,path,m',ep,_,hr,hz,he⟩:=markedCanonicalChildCorrect ht hs hc hd'.2.1
      have eq : targetH (code t) p=code z := by unfold targetH;rw [←ep,checkStatusExact,hr];simp
      obtain ⟨b,hb,eb⟩:=ih j hd.1 (Nat.lt_trans hd.1 hi) u U hU z m' hz he (hd'.2.2.1.trans eq)
      exact ⟨b,hb,eb.trans hd.2.2.2⟩
    have eq:=markedCanonicalTagCorrect ht hs ho
    rw [eq] at hcases
    cases hm with
    | zero=>simp [Shape.tag] at hcases
    | atom=>
      simp only [Shape.tag,Nat.reduceEqDiff,true_and,false_and,false_or,or_false] at hcases
      obtain ⟨an,hk,he,ht',hlt⟩:=hcases
      refine ⟨.indexed (2*(headH a/2)) .unit,.atom _ hlt,?_⟩
      have ea : 2*(headH a/2)=headH a := by omega
      rw [Address.code,ea]
      change encode 5 (encode (headH a) 0)+1=a
      rw [←ht',pairParts,←hk,addressParts an]
    | one=>
      simp only [Shape.tag,Nat.reduceEqDiff,true_and,false_and,false_or,or_false] at hcases
      exact ⟨.unit,.one,hcases.symm⟩
    | @add v u A B hv hu=>
      simp only [Shape.tag,Nat.reduceEqDiff,true_and,false_and,false_or,or_false] at hcases
      obtain ⟨an,hc⟩:=hcases
      rcases hc with ⟨hk,hc⟩|⟨hk,hc⟩
      · obtain ⟨b,hb,eb⟩:=childRun v A hv 0 j p (payloadH a) (.addLeft _ _) hc
        exact ⟨.left b,.left hb,by rw [Address.code,eb,←hk,addressParts an]⟩
      · obtain ⟨b,hb,eb⟩:=childRun u B hu 1 j p (payloadH a) (.addRight _ _) hc
        exact ⟨.right b,.right hb,by rw [Address.code,eb];exact congrArg (fun k=>encode k (payloadH a)+1) hk.symm |>.trans (addressParts an)⟩
    | @product v u A B hv hu=>
      simp only [Shape.tag,Nat.reduceEqDiff,true_and,false_and,false_or,or_false] at hcases
      obtain ⟨an,hk,hc,hd⟩:=hcases
      obtain ⟨b,hb,eb⟩:=childRun u B hu 1 j p (headH a) (.productRight _ _) hc
      obtain ⟨c,hc,ec⟩:=childRun v A hv 0 k s (tailH a) (.productLeft _ _) hd
      exact ⟨.product b c,.product hb hc,by rw [Address.code,eb,ec,pairParts,←hk,addressParts an]⟩
    | @exp u U hu=>
      simp only [Shape.tag,Nat.reduceEqDiff,true_and,false_and,false_or,or_false] at hcases
      rcases hcases with ⟨hn,_⟩|⟨_,an,hk,hc,hd,he⟩
      · exact ⟨.expNil,.exp (xs:=[]) (by simp) (by simp),hn.symm⟩
      · obtain ⟨b,hb,eb⟩:=childRun u U hu 0 j p (headH a) (.exp _) hc
        obtain ⟨c,hc,ec⟩:=ih k hd.1 (Nat.lt_trans hd.1 hi) (.exp u) (.exp U) (.exp hu) t m hs ht (hd.2.1.trans hq)
        have et : c.code=tailH a := ec.trans hd.2.2
        cases hc with
        | @exp _ xs hs' hp=>
          have np : ∀ x∈xs,Address.before b x=false := by
            cases xs with
            | nil=>simp
            | cons y ys=>
              rw [List.pairwise_cons] at hp
              have hy:=hs' y (by simp)
              have en : headH (tailH a)=y.code := by
                rw [←et];simp [Address.exponent,Address.code,headH,payloadH,decoded]
              have nen : tailH a≠Address.code .expNil := by
                intro he
                have ee:=Address.codeInjective (et.trans he)
                cases ee
              have nb : Address.before b y=false := by
                apply coordNonincRev hu hb hy
                rcases he with hn|⟨_,_,h⟩
                · exact (nen hn).elim
                · rw [en,←eb] at h
                  rcases h with eq|lt
                  · exact .inl (Address.codeInjective eq)
                  · right;rw [addressComparePRExact] at lt;cases hh : Address.before y b <;> simp_all
              intro x hx
              rcases List.mem_cons.mp hx with rfl|hx
              · exact nb
              · exact coordNonincExtend hu hb hy (hs' x (by simp [hx])) nb (hp.1 x hx)
          refine ⟨Address.exponent (b::xs),.exp ?_ ?_,?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl|hx
            · exact hb
            · exact hs' x hx
          · exact List.pairwise_cons.mpr ⟨np,hp⟩
          · rw [Address.exponent,Address.code,eb,et,pairParts,←hk,addressParts an]
    | @indexed f u U runs means=>
      simp only [Shape.tag,Nat.reduceEqDiff,true_and,false_and,false_or,or_false] at hcases
      obtain ⟨an,hk,odd,hc⟩:=hcases
      let n:=headH a/2
      have ea : 2*n+1=headH a := by dsimp [n];omega
      obtain ⟨b,hb,eb⟩:=childRun (u n) (U n) (means n) n j p (tailH a) (.indexed _ _) hc
      exact ⟨.indexed (2*n+1) b,.indexed hb,by rw [Address.code,ea,eb,pairParts,←hk,addressParts an]⟩

theorem openFlatReceiptSound {k r : Nat} {v : Value} {s : Shape} (h : ShapeMeaning v s)
    {a : Address} {t : Term} {m : MarkedValue} (hs : ShapeTraversal s m) (ht : MarkedRealizes t m)
    (hr : test openValidReceipt r (encode (code t) (encode k a.code))=1) : Coord k s a := by
  obtain ⟨hi,hg,hq,ha⟩:=(openReceiptExact _ _ _ _).mp hr
  obtain ⟨b,hb,eb⟩:=openRowSound _ _ hg _ hi v s h t m hs ht hq
  exact Address.codeInjective (eb.trans ha) ▸ hb

theorem openFlatReceiptIff {k : Nat} {v : Value} {s : Shape} (h : ShapeMeaning v s)
    {a : Address} {t : Term} {m : MarkedValue} (hs : ShapeTraversal s m) (ht : MarkedRealizes t m) :
    (∃ r,test openValidReceipt r (encode (code t) (encode k a.code))=1) ↔ Coord k s a :=
  ⟨fun ⟨_,hr⟩=>openFlatReceiptSound h hs ht hr,fun ha=>openFlatReceiptComplete h ha hs ht⟩

#print axioms openFlatReceiptSound
#print axioms openFlatReceiptIff
end NativeLongAsk.OrderSemantic.OpenAggregate
