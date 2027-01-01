import OrdinalAnalysisMathlib.TraceIndexedAmalgamation

/-! Amalgamate two strictly increasing finite tuples using occurrence
ranks rather than deduplicating overlaps. The rank maps may leave
holes; the comparison is unchanged by the associated embedding of
the dense finite union. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace OrdinalAnalysis.OrdinaryBH.TraceIndexed
universe u
open Capability.Operator
open scoped Classical

noncomputable def countBelow {α : Type*} [LinearOrder α] (w : List α) (x : α) : Nat :=
  (w.filter (fun y=>decide (y<x))).length

theorem countBelowMono {α : Type*} [LinearOrder α] (w : List α) {a b : α} (hab : a<b) :
    countBelow w a≤countBelow w b := by
  induction w with
  | nil=>exact Nat.le_refl _
  | cons x xs ih=>
    by_cases h:x<a
    · have h':=lt_trans h hab
      simpa [countBelow,h,h'] using ih
    · by_cases h':x<b
      · simp [countBelow,h,h'] at *;omega
      · simpa [countBelow,h,h'] using ih

theorem countBelowStrict {α : Type*} [LinearOrder α] (w : List α) {a b : α} (ha : a∈w) (hab : a<b) :
    countBelow w a<countBelow w b := by
  induction w with
  | nil=>simp at ha
  | cons x xs ih=>
    rcases List.mem_cons.mp ha with rfl|ha
    · have h:=countBelowMono xs hab
      simp [countBelow,hab] at *;omega
    · have lt:=ih ha
      by_cases h:x<a
      · have h':=lt_trans h hab
        simpa [countBelow,h,h'] using lt
      · by_cases h':x<b
        · simp [countBelow,h,h'] at *;omega
        · simpa [countBelow,h,h'] using lt

theorem countBelowBound {α : Type*} [LinearOrder α] (w : List α) (x : α) :
    countBelow w x≤w.length := List.length_filter_le _ _

theorem countBelowAt {α : Type*} [LinearOrder α] (w : List α)
    (inc : w.Pairwise (·<·)) (i : Nat) (hi : i<w.length) :
    countBelow w w[i]=i := by
  induction w generalizing i with
  | nil=>simp at hi
  | cons a w ih=>
    rw [List.pairwise_cons] at inc
    cases i with
    | zero=>
      have h : (w.filter (fun y=>decide (y<a)))=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        obtain ⟨hy,hr⟩:=List.mem_filter.mp hy
        exact lt_irrefl a (lt_trans (inc.1 y hy) (of_decide_eq_true hr))
      simp [countBelow,h]
    | succ i=>
      have hi' : i<w.length:=by simpa using hi
      have ha:=inc.1 w[i] (List.getElem_mem hi')
      have e:=ih inc.2 i hi'
      simp [countBelow,ha] at *
      omega

variable {k l : Nat} (v : Fin k→OrdVal.{u}) (w : Fin l→OrdVal.{u})

noncomputable def multiplicityRank (a : Tag k l) : Nat :=
  countBelow (List.ofFn v++List.ofFn w) (tagValue v w a)

theorem tagInUnion (a : Tag k l) : tagValue v w a∈List.ofFn v++List.ofFn w := by
  cases a with
  | inl i=>apply List.mem_append_left;exact List.mem_ofFn.mpr ⟨i,rfl⟩
  | inr j=>apply List.mem_append_right;exact List.mem_ofFn.mpr ⟨j,rfl⟩

theorem multiplicityRankStrict (a b : Tag k l) (h : tagValue v w a<tagValue v w b) :
    multiplicityRank v w a<multiplicityRank v w b :=
  countBelowStrict _ (tagInUnion v w a) h

theorem multiplicityRankBound (a : Tag k l) : multiplicityRank v w a<k+l+1 := by
  have h:=countBelowBound (List.ofFn v++List.ofFn w) (tagValue v w a)
  simp at h
  exact Nat.lt_succ_of_le h

theorem multiplicityCrossLeft (hv : StrictMono v) (i : Fin k) :
    multiplicityRank v w (.inl i)=i.val+countBelow (List.ofFn w) (v i) := by
  unfold multiplicityRank countBelow tagValue
  rw [List.filter_append,List.length_append]
  have pair : (List.ofFn v).Pairwise (·<·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa [List.getElem_ofFn] using hv (show (⟨i,by simpa using hi⟩:Fin k)<⟨j,by simpa using hj⟩ from hij)
  have e:=countBelowAt (List.ofFn v) pair i.val (by simp)
  change countBelow (List.ofFn v) (v i)+_ = _
  have eq : (List.ofFn v)[i.val]=v i:=by simp
  rw [eq] at e
  rw [e]

theorem multiplicityCrossRight (hw : StrictMono w) (j : Fin l) :
    multiplicityRank v w (.inr j)=j.val+countBelow (List.ofFn v) (w j) := by
  unfold multiplicityRank countBelow tagValue
  rw [List.filter_append,List.length_append]
  have pair : (List.ofFn w).Pairwise (·<·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa [List.getElem_ofFn] using hw (show (⟨i,by simpa using hi⟩:Fin l)<⟨j,by simpa using hj⟩ from hij)
  have e:=countBelowAt (List.ofFn w) pair j.val (by simp)
  change _+countBelow (List.ofFn w) (w j)=_
  have eq : (List.ofFn w)[j.val]=w j:=by simp
  rw [eq] at e
  rw [e,Nat.add_comm]

/-- The sparse ranks factor the two supplied tuples through the dense
finite amalgamation, and the order functor preserves that factorization.
No artificial new ordinal is inserted into a possible successor gap. -/
theorem multiplicityDecision {F : OrderFunctor.{u+1}} {S : FiniteSupport F} {L : Alphabet S}
    (Q : FiniteDecision L) (r s : Nat) (hr : L.signature.admitted r) (hs : L.signature.admitted s)
    (v : Fin (L.signature.arity r)→OrdVal.{u}) (w : Fin (L.signature.arity s)→OrdVal.{u})
    (hv : StrictMono v) (hw : StrictMono w) :
    Q.beforeAt r s (L.signature.arity r+L.signature.arity s+1)
      (fun i=>multiplicityRank v w (.inl i)) (fun j=>multiplicityRank v w (.inr j))=true ↔
    (F.obj omegaOneOrder.{u}).lt ((F.map (tupleEmbed v hv)).embed (L.decode r hr).val)
      ((F.map (tupleEmbed w hw)).embed (L.decode s hs).val) := by
  classical
  let k:=L.signature.arity r
  let l:=L.signature.arity s
  let M:=k+l+1
  let d:=ordinalDiagram v w
  let N:=(representatives d).card
  let denseP (i : Fin k) : Fin N:=⟨tagRank d (.inl i),rankBound v w hv hw (.inl i)⟩
  let denseQ (j : Fin l) : Fin N:=⟨tagRank d (.inr j),rankBound v w hv hw (.inr j)⟩
  let sparseP (i : Fin k) : Fin M:=⟨multiplicityRank v w (.inl i),multiplicityRankBound v w (.inl i)⟩
  let sparseQ (j : Fin l) : Fin M:=⟨multiplicityRank v w (.inr j),multiplicityRankBound v w (.inr j)⟩
  have hdp : StrictMono denseP:=fun i j h=>rankLt v w hv hw (.inl i) (.inl j) (hv h)
  have hdq : StrictMono denseQ:=fun i j h=>rankLt v w hv hw (.inr i) (.inr j) (hw h)
  have hsp : StrictMono sparseP:=fun i j h=>multiplicityRankStrict v w (.inl i) (.inl j) (hv h)
  have hsq : StrictMono sparseQ:=fun i j h=>multiplicityRankStrict v w (.inr i) (.inr j) (hw h)
  obtain ⟨z,hz,hzr⟩:=amalgamation v w hv hw
  -- Every dense position comes from a selected representative.
  let f (x : representatives d) : Fin N:=⟨tagRank d x.val,rankBound v w hv hw x.val⟩
  have hf : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rankInjective v w hv hw,by simp⟩).2
  have hzIn (i : Fin N) : z i∈List.ofFn v++List.ofFn w := by
    obtain ⟨t,ht⟩:=hf i
    have q:=hzr t.val
    change z (f t)=_ at q
    rw [ht] at q
    rw [q]
    exact tagInUnion v w _
  let e (i : Fin N) : Fin M := ⟨countBelow (List.ofFn v++List.ofFn w) (z i),by
    have h:=countBelowBound (List.ofFn v++List.ofFn w) (z i)
    simp only [List.length_append,List.length_ofFn] at h
    exact Nat.lt_succ_of_le h⟩
  have he : StrictMono e := fun i j h=>countBelowStrict _ (hzIn i) (hz h)
  have ep : RelationalEmbedding.comp (finiteTupleEmbed denseP hdp) (finiteTupleEmbed e he)=finiteTupleEmbed sparseP hsp := by
    apply RelationalEmbedding.extensional
    intro i
    apply ULift.ext
    apply Fin.ext
    change countBelow (List.ofFn v++List.ofFn w) (z (denseP i.down))=_
    rw [show z (denseP i.down)=v i.down from hzr (.inl i.down)]
    rfl
  have eq : RelationalEmbedding.comp (finiteTupleEmbed denseQ hdq) (finiteTupleEmbed e he)=finiteTupleEmbed sparseQ hsq := by
    apply RelationalEmbedding.extensional
    intro j
    apply ULift.ext
    apply Fin.ext
    change countBelow (List.ofFn v++List.ofFn w) (z (denseQ j.down))=_
    rw [show z (denseQ j.down)=w j.down from hzr (.inr j.down)]
    rfl
  change Q.beforeAt r s M (fun i=>(sparseP i).val) (fun j=>(sparseQ j).val)=true ↔ _
  rw [Q.beforeExact r s M hr hs sparseP sparseQ hsp hsq,←ep,←eq,F.composition,F.composition,(F.map (finiteTupleEmbed e he)).exact]
  have ep' : RelationalEmbedding.comp (finiteTupleEmbed denseP hdp) (tupleEmbed z hz)=tupleEmbed v hv :=
    RelationalEmbedding.extensional (fun i=>hzr (.inl i.down))
  have eq' : RelationalEmbedding.comp (finiteTupleEmbed denseQ hdq) (tupleEmbed z hz)=tupleEmbed w hw :=
    RelationalEmbedding.extensional (fun j=>hzr (.inr j.down))
  rw [←(F.map (tupleEmbed z hz)).exact,←F.composition,←F.composition,ep',eq']

#print axioms multiplicityDecision
end OrdinalAnalysis.OrdinaryBH.TraceIndexed
