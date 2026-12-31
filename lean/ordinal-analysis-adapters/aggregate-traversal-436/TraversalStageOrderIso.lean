import TraversalPositionHost
import NativeSelectedSemantics
import TraversalPositionStock
import OrdinalAnalysisAdaptersAggregate436.StageAddresses

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.TraversalPositionHost
open NativeLongAsk NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.TraversalPosition
open NativeQuery.NativeAnnotationErasure Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open NativeQuery.RawSourceOrder NativeLongAsk.ReceiptProofPlan.Numeric OrdinalAnalysis

/-- Completeness works by the actual independent order meaning. Existing
rows are never altered. Every new row points back to positions already built. -/
theorem extendAdmits {v : Value} {A : RelationalOrder.{0}} (h : Meaning v A) :
    ∀ a, Admits v a → ∀ w : List Nat, GoodH (pack w) → ∀ t : Term,
      TraversalPathHost.Realizes t (eraseVal v) → Extend w (code t) a.code := by
  induction h with
  | zero =>
    intro a ha
    cases ha
  | one =>
    intro a ha w hw t ht
    cases ha
    obtain ⟨o,ho⟩ := tagCanonicalExists _ _ ht ConstructorOf.one
    have hk := tagCorrect ht ConstructorOf.one ho
    exact extendRow _ _ o 0 0 0 0 hw ho (.inl ⟨hk,rfl⟩)
  | @add v u A B ha hb ia ib =>
    intro a had w hw t ht
    obtain ⟨o,ho⟩ := tagCanonicalExists _ _ ht (ConstructorOf.add (eraseVal v) (eraseVal u))
    have hk := tagCorrect ht (ConstructorOf.add (eraseVal v) (eraseVal u)) ho
    cases had with
    | @left _ _ a had =>
      have hc : ChildOf (eraseVal (.add v u)) (childLabels 2 0) (eraseVal v) := .addLeft _ _
      obtain ⟨ws,p,pre,hg,hp,⟨e⟩⟩ := extendRealChild ht hc (ia a had) hw
      obtain ⟨w',pr,hg',he⟩ := extendRow (code t) (Address.left a).code o e.index p 0 0 hg ho
        (.inr (.inl ⟨hk,by simp [Address.code],.inl ⟨by simp [tagH,Address.code,decoded],
          by simpa [payloadH,Address.code,decoded] using e.child hp⟩⟩))
      exact ⟨w',pre.trans pr,hg',he⟩
    | @right _ _ a had =>
      have hc : ChildOf (eraseVal (.add v u)) (childLabels 2 1) (eraseVal u) := .addRight _ _
      obtain ⟨ws,p,pre,hg,hp,⟨e⟩⟩ := extendRealChild ht hc (ib a had) hw
      obtain ⟨w',pr,hg',he⟩ := extendRow (code t) (Address.right a).code o e.index p 0 0 hg ho
        (.inr (.inl ⟨hk,by simp [Address.code],.inr ⟨by simp [tagH,Address.code,decoded],
          by simpa [payloadH,Address.code,decoded] using e.child hp⟩⟩))
      exact ⟨w',pre.trans pr,hg',he⟩
  | @product v u A B ha hb ia ib =>
    intro a had w hw t ht
    obtain ⟨o,ho⟩ := tagCanonicalExists _ _ ht (ConstructorOf.product (eraseVal v) (eraseVal u))
    have hk := tagCorrect ht (ConstructorOf.product (eraseVal v) (eraseVal u)) ho
    cases had with
    | @product _ _ a b hA hB =>
      have hr : ChildOf (eraseVal (.product v u)) (childLabels 2 1) (eraseVal u) := .productRight _ _
      have hl : ChildOf (eraseVal (.product v u)) (childLabels 2 0) (eraseVal v) := .productLeft _ _
      obtain ⟨ws,p,pre,hg,hp,⟨e⟩⟩ := extendRealChild ht hr (ib a hA) hw
      obtain ⟨wt,p',pr,hg',hp',⟨e'⟩⟩ := extendRealChild ht hl (ia b hB) hg
      let f := e.lift pr
      obtain ⟨w',pr',hg'',he⟩ := extendRow (code t) (Address.product a b).code o f.index p e'.index p' hg' ho
        (.inr (.inr (.inl ⟨hk,by simp [Address.code],by simp [tagH,Address.code,decoded],
          by simpa [headH,payloadH,Address.code,decoded] using f.child hp,
          by simpa [tailH,payloadH,Address.code,decoded] using e'.child hp'⟩)))
      exact ⟨w',(pre.trans pr).trans pr',hg'',he⟩
  | @exp v A hm ih =>
    intro a ha
    cases ha with
    | @exponent _ xs hvalid hpair =>
      induction xs with
      | nil =>
        intro w hw t ht
        obtain ⟨o,ho⟩ := tagCanonicalExists _ _ ht (ConstructorOf.exp (eraseVal v))
        have hk := tagCorrect ht (ConstructorOf.exp (eraseVal v)) ho
        exact extendRow _ _ o 0 0 0 0 hw ho (.inr (.inr (.inr (.inl ⟨hk,.inl rfl⟩))))
      | cons a as it =>
        intro w hw t ht
        rw [List.pairwise_cons] at hpair
        obtain ⟨o,ho⟩ := tagCanonicalExists _ _ ht (ConstructorOf.exp (eraseVal v))
        have hk := tagCorrect ht (ConstructorOf.exp (eraseVal v)) ho
        have hc : ChildOf (eraseVal (.exp v)) (childLabels 1 0) (eraseVal v) := .exp _
        obtain ⟨ws,p,pre,hg,hp,⟨e⟩⟩ := extendRealChild ht hc (ih a (hvalid _ (by simp))) hw
        obtain ⟨wt,pr,hg',⟨e'⟩⟩ := it hpair.2 (fun x hx=>hvalid x (by simp [hx])) ws hg t ht
        let f := e.lift pr
        have et : ExpTailH (Address.exponent (a::as)).code := by
          cases as with
          | nil => exact .inl (by simp [ExpTailH,tailH,payloadH,Address.exponent,Address.code,decoded])
          | cons b bs =>
            right
            simp only [Address.exponent,Address.code,tailH,payloadH,headH,tagH,Nat.add_sub_cancel,decoded,Nat.succ_ne_zero,true_and]
            have hb := hvalid b (by simp)
            have ha := hvalid a (by simp)
            have hnot := hpair.1 b (by simp)
            refine ⟨by omega,?_⟩
            rcases noninc hm ha hb hnot with rfl|hh
            · exact .inl rfl
            · right
              rw [addressComparePRExact,hh]
              decide
        obtain ⟨w',pr',hg'',he⟩ := extendRow (code t) (Address.exponent (a::as)).code o f.index p e'.index 0 hg' ho
          (.inr (.inr (.inr (.inl ⟨hk,.inr ⟨by simp [Address.exponent,Address.code],
            by simp [tagH,Address.exponent,Address.code,decoded],
            by simpa [headH,payloadH,Address.exponent,Address.code,decoded] using f.child hp,
            by simpa [tailH,payloadH,Address.exponent,Address.code,decoded] using e'.tail,
            et⟩⟩))))
        exact ⟨w',(pre.trans pr).trans pr',hg'',he⟩
  | @indexed f A v runs meanings ih =>
    intro a ha w hw t ht
    cases ha with
    | @indexed _ u n a hu had =>
      have eq := Run.unique hu (runs n)
      subst u
      have hc : ChildOf (eraseVal (.indexed f)) (childLabels 2 n) (eraseVal (v n)) :=
        .indexed _ _ _ (runs n).erases
      obtain ⟨o,ho⟩ := tagCanonicalExists _ _ ht (ConstructorOf.indexed (eraseVal f))
      have hk := tagCorrect ht (ConstructorOf.indexed (eraseVal f)) ho
      obtain ⟨ws,p,pre,hg,hp,⟨e⟩⟩ := extendRealChild ht hc (ih n a had) hw
      obtain ⟨w',pr,hg',he⟩ := extendRow (code t) (Address.indexed n a).code o e.index p 0 0 hg ho
        (.inr (.inr (.inr (.inr ⟨hk,by simp [Address.code],
          by simp [tagH,Address.code,decoded],
          by simpa [headH,tailH,payloadH,Address.code,decoded] using e.child hp⟩))))
      exact ⟨w',pre.trans pr,hg',he⟩

theorem receiptComplete {v : Value} {A : RelationalOrder.{0}} (h : Meaning v A)
    {a : Address} (ha : Admits v a) {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) :
    ∃ r, test validReceipt r (encode (code t) a.code)=1 := by
  have g : GoodH (pack []) := by intro i; simp [unpack_pack]
  obtain ⟨w,_,hg,⟨e⟩⟩ := extendAdmits h a ha [] g t ht
  refine ⟨encode (pack w) e.index,(receiptExact _ _ _).mpr ?_⟩
  unfold ReceiptH
  simp only [decoded,unpack_pack]
  exact ⟨e.bound,hg,e.source,e.address⟩

#print axioms extendAdmits
#print axioms receiptComplete
end NativeLongAsk.OrderSemantic.TraversalPositionHost

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.TraversalPositionHost
open NativeLongAsk NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.TraversalPosition
open NativeQuery.NativeAnnotationErasure Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open NativeQuery.RawSourceOrder NativeLongAsk.ReceiptProofPlan.Numeric OrdinalAnalysis

theorem addressParts {a : Nat} (h : a≠0) :
    encode (tagH a) (payloadH a)+1=a := by
  unfold tagH payloadH
  rw [encoded]
  omega

theorem pairParts (a : Nat) : encode (headH a) (tailH a)=payloadH a := by
  unfold headH tailH
  exact encoded _

theorem nonincExtend {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {a b c : Address} (ha : Admits v a) (hb : Admits v b) (hc : Admits v c)
    (hab : Address.before a b=false) (hbc : Address.before b c=false) :
    Address.before a c=false := by
  let e:=Classical.choice hm.addressRep
  have h1 : ¬e.order.lt ⟨a,ha⟩ ⟨b,hb⟩ := by
    change ¬Address.before a b=true
    rw [hab]; decide
  have h2 : ¬e.order.lt ⟨b,hb⟩ ⟨c,hc⟩ := by
    change ¬Address.before b c=true
    rw [hbc]; decide
  cases h : Address.before a c with
  | false => rfl
  | true =>
    have h3 : e.order.lt ⟨a,ha⟩ ⟨c,hc⟩ := h
    rcases e.order.total ⟨a,ha⟩ ⟨b,hb⟩ with eq|lt|gt
    · exact False.elim (h2 (eq ▸ h3))
    · exact False.elim (h1 lt)
    · exact False.elim (h2 (e.order.trans _ _ _ gt h3))

theorem nonincRev {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {a b : Address} (ha : Admits v a) (hb : Admits v b)
    (h : b=a ∨ Address.before b a=true) : Address.before a b=false := by
  let e := Classical.choice hm.addressRep
  cases he : Address.before a b with
  | false => rfl
  | true =>
    have hlt : e.order.lt ⟨a,ha⟩ ⟨b,hb⟩ := he
    rcases h with rfl|h
    · exact False.elim (e.order.irrefl _ hlt)
    · exact False.elim (e.order.irrefl _ (e.order.trans _ _ _ hlt h))

/-- The reverse direction uses the backward-row indices, not
an assumed property of the traversal. -/
theorem rowSound (w : Nat) (hg : GoodH w) (i : Nat) (hi : i<(unpack w).length) :
    ∀ v A, Meaning v A → ∀ t : Term, TraversalPathHost.Realizes t (eraseVal v) →
      qH (rowH i w)=code t →
      ∃ a : Address, Admits v a ∧ a.code=aH (rowH i w) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro v A hm t ht hq
    let r := rowH i w
    let a := aH r
    let o := oH r
    let j := i0H r
    let p := p0H r
    let k := i1H r
    let s := p1H r
    have hrow := hg i hi
    change test canonicalTag o (qH r)=1 ∧ _ at hrow
    obtain ⟨ho,hcases⟩ := hrow
    rw [hq] at ho
    have childRun : ∀ u U, Meaning u U → ∀ arity n j p addr,
        ChildOf (eraseVal v) (childLabels arity n) (eraseVal u) →
        ChildDataH w i (qH r) j p arity n addr →
        ∃ b, Admits u b ∧ Address.code b=addr := by
      intro u U hU arity n j p addr hc hd
      have hd' := hd
      rw [hq] at hd'
      obtain ⟨z,eq,hz⟩ := childCorrect ht hc hd'.2.1
      obtain ⟨b,hb,eb⟩ := ih j hd.1 (Nat.lt_trans hd.1 hi) u U hU z hz
        (hd'.2.2.1.trans eq.symm)
      exact ⟨b,hb,eb.trans hd.2.2.2⟩
    cases hm with
    | zero =>
      have eq := tagCorrect ht ConstructorOf.zero ho
      rw [eq] at hcases
      simp at hcases
    | one =>
      have eq := tagCorrect ht ConstructorOf.one ho
      rw [eq] at hcases
      simp only [Nat.reduceEqDiff,true_and,false_and,false_or,or_false] at hcases
      exact ⟨.unit,.one,hcases.symm⟩
    | @add v u A B hv hu =>
      have eq := tagCorrect ht (ConstructorOf.add (eraseVal v) (eraseVal u)) ho
      rw [eq] at hcases
      simp only [Nat.reduceEqDiff,true_and,false_and,false_or,or_false] at hcases
      obtain ⟨an,hc⟩ := hcases
      rcases hc with ⟨hk,hc⟩|⟨hk,hc⟩
      · obtain ⟨b,hb,eb⟩ := childRun v A hv 2 0 j p (payloadH a) (.addLeft _ _) hc
        exact ⟨.left b,.left hb,by rw [Address.code,eb,←hk,addressParts an]⟩
      · obtain ⟨b,hb,eb⟩ := childRun u B hu 2 1 j p (payloadH a) (.addRight _ _) hc
        exact ⟨.right b,.right hb,by
          rw [Address.code,eb]
          exact congrArg (fun k=>encode k (payloadH a)+1) hk.symm |>.trans (addressParts an)⟩
    | @product v u A B hv hu =>
      have eq := tagCorrect ht (ConstructorOf.product (eraseVal v) (eraseVal u)) ho
      rw [eq] at hcases
      simp only [Nat.reduceEqDiff,true_and,false_and,false_or,or_false] at hcases
      obtain ⟨an,hk,hc,hd⟩ := hcases
      obtain ⟨b,hb,eb⟩ := childRun u B hu 2 1 j p (headH a) (.productRight _ _) hc
      obtain ⟨c,hc,ec⟩ := childRun v A hv 2 0 k s (tailH a) (.productLeft _ _) hd
      exact ⟨.product b c,.product hb hc,by rw [Address.code,eb,ec,pairParts,←hk,addressParts an]⟩
    | @exp u U hu =>
      have eq := tagCorrect ht (ConstructorOf.exp (eraseVal u)) ho
      rw [eq] at hcases
      simp only [Nat.reduceEqDiff,true_and,false_and,false_or,or_false] at hcases
      rcases hcases with hn|⟨an,hk,hc,hd,he⟩
      · exact ⟨.expNil,.exponent (xs:=[]) (by simp) (by simp),hn.symm⟩
      · obtain ⟨b,hb,eb⟩ := childRun u U hu 1 0 j p (headH a) (.exp _) hc
        obtain ⟨c,hc,ec⟩ := ih k hd.1 (Nat.lt_trans hd.1 hi) (.exp u) (RelationalOrder.exponentWords U) (.exp hu) t ht (hd.2.1.trans hq)
        have et : c.code=tailH a := ec.trans hd.2.2
        cases hc with
        | @exponent _ xs hs hp =>
          have np : ∀ x∈xs,Address.before b x=false := by
            cases xs with
            | nil => simp
            | cons y ys =>
              rw [List.pairwise_cons] at hp
              have hy := hs y (by simp)
              have en : headH (tailH a)=y.code := by
                rw [←et]; simp [Address.exponent,Address.code,headH,payloadH,decoded]
              have nen : tailH a≠Address.code .expNil := by
                intro he
                have ee := Address.codeInjective (et.trans he)
                cases ee
              have nb : Address.before b y=false := by
                apply nonincRev hu hb hy
                rcases he with hn|⟨_,_,h⟩
                · exact (nen hn).elim
                · rw [en,←eb] at h
                  rcases h with eq|lt
                  · exact .inl (Address.codeInjective eq)
                  · right
                    rw [addressComparePRExact] at lt
                    cases hh : Address.before y b <;> simp_all
              intro x hx
              rcases List.mem_cons.mp hx with rfl|hx
              · exact nb
              · exact nonincExtend hu hb hy (hs x (by simp [hx])) nb (hp.1 x hx)
          refine ⟨Address.exponent (b::xs),.exponent ?_ ?_,?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl|hx
            · exact hb
            · exact hs x hx
          · exact List.pairwise_cons.mpr ⟨np,hp⟩
          · rw [Address.exponent,Address.code,eb,et,pairParts,←hk,addressParts an]
    | @indexed f U u runs means =>
      have eq := tagCorrect ht (ConstructorOf.indexed (eraseVal f)) ho
      rw [eq] at hcases
      simp only [Nat.reduceEqDiff,true_and,false_and,false_or,or_false] at hcases
      obtain ⟨an,hk,hc⟩ := hcases
      let n := headH a
      have hr : ChildOf (eraseVal (.indexed f)) (childLabels 2 n) (eraseVal (u n)) :=
        .indexed _ _ _ (runs n).erases
      obtain ⟨b,hb,eb⟩ := childRun (u n) (U n) (means n) 2 n j p (tailH a) hr hc
      exact ⟨.indexed n b,.indexed (runs n) hb,by rw [Address.code,eb,pairParts,←hk,addressParts an]⟩

theorem receiptSound {v : Value} {A : RelationalOrder.{0}} (h : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) {r a : Nat}
    (hr : test validReceipt r (encode (code t) a)=1) :
    ∃ x : Address,Admits v x ∧ x.code=a := by
  obtain ⟨hi,hg,hq,ha⟩ := (receiptExact _ _ _).mp hr
  obtain ⟨x,hx,ex⟩ := rowSound _ hg _ hi v A h t ht hq
  exact ⟨x,hx,ex.trans ha⟩

#print axioms receiptSound
end NativeLongAsk.OrderSemantic.TraversalPositionHost

set_option autoImplicit false
set_option maxHeartbeats 300000
namespace NativeLongAsk.OrderSemantic.TraversalPositionHost
open NativeLongAsk NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.TraversalPosition
open NativeQuery.NativeAnnotationErasure Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open NativeQuery.RawSourceOrder NativeLongAsk.ReceiptProofPlan.Numeric OrdinalAnalysis
open NativeLazyReceipt
attribute [local irreducible] validReceipt leastPosition validPosition paddedPositionBefore

def receiptAddr (r : Nat) := aH (rowH (decode r).2 (decode r).1)

theorem validPositionEval (q r : Nat) :
    unary (validPosition q) r=test leastPosition r (encode q (receiptAddr r)) := by
  unfold validPosition unary receiptAddr
  simp only [runTwo,runPair,runConstant,receiptRow,receiptIndex,receiptWord,runOne,runFirst,runSecond,ra,fieldEval,rowEval,PR.eval,cons,Fin.cases_zero,aH]

theorem leastAddr {q a r : Nat} (hr : test leastPosition r (encode q a)=1) :
    receiptAddr r=a := by
  unfold leastPosition at hr
  obtain ⟨_,_,_,ha⟩ := (receiptExact _ _ _).mp ((leastAcceptExact _ _ _).mp hr).1
  exact ha

theorem validCanon {q a r : Nat} (hr : test leastPosition r (encode q a)=1) :
    unary (validPosition q) r=1 := by
  rw [validPositionEval,leastAddr hr]
  exact hr

theorem canonExists {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) {a : Address} (ha : Admits v a) :
    ∃ r,test leastPosition r (encode (code t) a.code)=1 := by
  unfold leastPosition
  exact leastAcceptExists _ _ (receiptComplete hm ha ht)

noncomputable def canonName {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) (a : {a : Address // Admits v a}) : Nat :=
  Classical.choose (canonExists hm ht a.property)

theorem canonNameSpec {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) (a : {a : Address // Admits v a}) :
    test leastPosition (canonName hm ht a) (encode (code t) a.val.code)=1 :=
  Classical.choose_spec (canonExists hm ht a.property)

theorem validCompare {q r s : Nat} (hr : unary (validPosition q) r=1)
    (hs : unary (validPosition q) s=1) :
    test (paddedPositionBefore q) r s=test addressComparePR (receiptAddr r) (receiptAddr s) := by
  unfold test paddedPositionBefore
  simp only [runEq,runConstant,runOne,runTwo,proj0Host,proj1Host,hr,hs,ite_true,less,
    ra,receiptRow,receiptWord,receiptIndex,runFirst,runSecond,fieldEval,rowEval,receiptAddr,aH]
  rfl

theorem canonNameExact {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) (a b : {a : Address // Admits v a}) :
    test (paddedPositionBefore (code t)) (canonName hm ht a) (canonName hm ht b)=1 ↔
      Address.before a.val b.val=true := by
  have ha:=canonNameSpec hm ht a
  have hb:=canonNameSpec hm ht b
  rw [validCompare (validCanon ha) (validCanon hb),leastAddr ha,leastAddr hb,addressComparePRExact]
  cases Address.before a.val b.val <;> decide

theorem canonNameInjective {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) (a b : {a : Address // Admits v a})
    (h : canonName hm ht a=canonName hm ht b) : a=b := by
  have eq := congrArg receiptAddr h
  rw [leastAddr (canonNameSpec hm ht a),leastAddr (canonNameSpec hm ht b)] at eq
  exact Subtype.ext (Address.codeInjective eq)

theorem traversalRealizes {t : Term} {v : Value} (h : Eval t primitiveEnv v) :
    TraversalPathHost.Realizes (OrderTraversal.traversal t) (eraseVal v) := by
  obtain ⟨u,hu,eq⟩ := pureEvalTraversal h
  refine ⟨.app u (NativeLongAsk.numeral 0),NativeQuery.NativeSelectedSemantics.silentAppL hu _,?_⟩
  simp only [shape,eq]
  rfl

open Z3Source Z3Source.Diagram Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics

theorem fixedPureStageEmbedding {g b : Nat} {p : SemanticPotential g OrderFormation.root}
    (h : (semanticAlgebra g).synth b b OrderFormation.root=some p) :
    ∃ q : Nat, ∃ e : (potentialOrder p).Carrier → Nat,
      (∀ a b,e a=e b→a=b) ∧
      (∀ a b,test (paddedPositionBefore q) (e a) (e b)=1 ↔ (potentialOrder p).lt a b) ∧
      ∃ proof : Pf, infer (Ctx.empty (g+2)) proof=some ⟨[],[WO (formula (paddedPositionBefore q))]⟩ := by
  obtain ⟨hs,he,hm⟩ := ordinarySemanticStageMeaning h
  let t:=OrderTraversal.traversal (ordinaryWrap p.term)
  let ee:=potentialAddresses p
  let ht:=traversalRealizes he
  refine ⟨code t,fun x=>canonName hm ht ⟨ee.name x,ee.valid x⟩,?_,?_,?_⟩
  · intro a b h
    exact ee.injective _ _ (congrArg Subtype.val (canonNameInjective hm ht _ _ h))
  · intro a b
    exact (canonNameExact hm ht _ _).trans (ee.exact _ _)
  · have eh := fixedStageStock hs
    rw [NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tmCodeExact] at eh
    exact eh

#print axioms canonNameExact
#print axioms canonNameInjective
#print axioms traversalRealizes
#print axioms fixedPureStageEmbedding
end NativeLongAsk.OrderSemantic.TraversalPositionHost

set_option autoImplicit false
set_option maxHeartbeats 250000
namespace NativeLongAsk.OrderSemantic.TraversalPositionHost
open NativeLongAsk NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.TraversalPosition
open NativeQuery.NativeAnnotationErasure Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open NativeQuery.RawSourceOrder NativeLongAsk.ReceiptProofPlan.Numeric OrdinalAnalysis
open Z3Source Z3Source.Diagram Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
attribute [local irreducible] validReceipt leastPosition validPosition paddedPositionBefore

theorem canonNameSurjective {v : Value} {A : RelationalOrder.{0}} (hm : Meaning v A)
    {t : Term} (ht : TraversalPathHost.Realizes t (eraseVal v)) {r : Nat}
    (hr : unary (validPosition (code t)) r=1) :
    ∃ a : {a : Address // Admits v a},canonName hm ht a=r := by
  rw [validPositionEval] at hr
  have hraw : test validReceipt r (encode (code t) (receiptAddr r))=1 := by
    unfold leastPosition at hr
    exact (leastAcceptExact _ _ _).mp hr |>.1
  obtain ⟨a,ha,ea⟩ := receiptSound hm ht hraw
  let z : {a : Address // Admits v a} := ⟨a,ha⟩
  refine ⟨z,?_⟩
  have hc := canonNameSpec hm ht z
  change test leastPosition (canonName hm ht z) (encode (code t) a.code)=1 at hc
  rw [ea] at hc
  unfold leastPosition at hc hr
  exact leastAcceptUnique hc hr

theorem stageValidSurj {g : Nat} {p : SemanticPotential g OrderFormation.root}
    {t : Term}
    (ht : TraversalPathHost.Realizes t (eraseVal (potentialValue p))) (hm : Meaning (potentialValue p) (potentialOrder p))
    (r : Nat) (hr : unary (validPosition (code t)) r=1) :
    ∃ x : (potentialOrder p).Carrier,canonName hm ht ⟨(potentialAddresses p).name x,(potentialAddresses p).valid x⟩=r := by
  obtain ⟨z,hz⟩ := canonNameSurjective hm ht hr
  obtain ⟨x,hx⟩ := (potentialAddresses p).complete z.val z.property
  refine ⟨x,?_⟩
  have eh : (⟨(potentialAddresses p).name x,(potentialAddresses p).valid x⟩ :
      {a : Address // Admits (potentialValue p) a})=z := Subtype.ext hx
  rw [eh,hz]

/-- The order on the exact valid numerical carrier is literally
isomorphic to the independent pure stage order. The same PR order on all
natural codes (invalid codes in an initial numerical block) has an
accepted object-(Z_{g+2}) proof of well-foundedness. -/
theorem fixedPureStageOrderIso {g b : Nat} {p : SemanticPotential g OrderFormation.root}
    (h : (semanticAlgebra g).synth b b OrderFormation.root=some p) :
    ∃ q : Nat, ∃ e : (potentialOrder p).Carrier → {r : Nat // unary (validPosition q) r=1},
      (∀ a b,e a=e b→a=b) ∧
      (∀ r, ∃ a,e a=r) ∧
      (∀ a b,test (paddedPositionBefore q) (e a).val (e b).val=1 ↔ (potentialOrder p).lt a b) ∧
      ∃ proof : Pf, infer (Ctx.empty (g+2)) proof=some ⟨[],[WO (formula (paddedPositionBefore q))]⟩ := by
  obtain ⟨hs,he,hm⟩ := ordinarySemanticStageMeaning h
  let t:=OrderTraversal.traversal (ordinaryWrap p.term)
  let ee:=potentialAddresses p
  let ht:=traversalRealizes he
  refine ⟨code t,fun x=>⟨canonName hm ht ⟨ee.name x,ee.valid x⟩,validCanon (canonNameSpec hm ht _)⟩,?_,?_,?_,?_⟩
  · intro a b h
    have eq := congrArg Subtype.val h
    exact ee.injective _ _ (congrArg Subtype.val (canonNameInjective hm ht _ _ eq))
  · intro r
    obtain ⟨x,e⟩ := stageValidSurj ht hm r.val r.property
    exact ⟨x,Subtype.ext e⟩
  · intro a b
    exact (canonNameExact hm ht _ _).trans (ee.exact _ _)
  · have eh := fixedStageStock hs
    rw [NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.tmCodeExact] at eh
    exact eh

#print axioms canonNameSurjective
#print axioms fixedPureStageOrderIso
end NativeLongAsk.OrderSemantic.TraversalPositionHost
