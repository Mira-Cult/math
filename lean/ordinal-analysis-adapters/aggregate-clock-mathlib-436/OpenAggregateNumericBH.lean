import OpenAggregateFlatAlphabet
import MultiplicityAmalgamation
import Mathlib.Data.List.FinRange

/-! Actual raw numerical tree code for the ordinary minimal collapse
of the independent aggregate trace functor. The comparison theorem
identifies the literal primitive-recursive program with the ordinary
ordinal values, by induction on smaller pairs of finite nodes. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis Capability.Operator
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open OrdinalAnalysis.OrdinaryBH.TraceIndexed
universe u

def numericTreeCode {S : IndexedOrdinalSignature} : IndexedOrdinalTerm S→Nat
  | .var x=>nomatch x
  | .app r xs=>indexedNodeCode r (List.ofFn (fun i=>numericTreeCode (xs i)))

theorem numericTreeChildLt {S : IndexedOrdinalSignature} (r : Nat)
    (xs : Fin (S.arity r)→IndexedOrdinalTerm S) (i : Fin (S.arity r)) :
    numericTreeCode (xs i)<numericTreeCode (.app r xs) :=
  indexedChildLt (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem countCrossExact {k : Nat} (c : Fin k→Nat) (v : Fin k→OrdVal.{u}) (x : Nat) (a : OrdVal.{u})
    (h : ∀ i,numericLess (c i) x↔v i<a) :
    occurrenceRank numericLess (List.ofFn c) x=countBelow (List.ofFn v) a := by
  classical
  unfold occurrenceRank countBelow
  rw [List.ofFn_eq_map,List.ofFn_eq_map,List.filter_map,List.filter_map,List.length_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  change decide (numericLess (c i) x)=decide (v i<a)
  by_cases hi:v i<a
  · have e:=(h i).mpr hi;simp [hi,e]
  · have e:¬numericLess (c i) x:=fun e=>hi ((h i).mp e);simp [hi,e]

theorem crossRankVector {k l : Nat} (c : Fin k→Nat) (d : Fin l→Nat)
    (v : Fin k→OrdVal.{u}) (w : Fin l→OrdVal.{u}) (hv : StrictMono v)
    (h : ∀ i j,numericLess (d j) (c i)↔w j<v i) :
    (List.range (List.ofFn c).length).map (actualCrossRank (List.ofFn c) (List.ofFn d))=
      List.ofFn (fun i=>multiplicityRank v w (.inl i)) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.length_map,List.length_range,List.length_ofFn] at h₁
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  have e:i<k:=h₁
  rw [multiplicityCrossLeft v w hv ⟨i,e⟩]
  unfold actualCrossRank
  simp only [List.getElem?_ofFn,Option.getD_some]
  have ei : i<k:=e
  simp [ei,countCrossExact d w (c ⟨i,e⟩) (v ⟨i,e⟩) (h ⟨i,e⟩)]

theorem multiplicitySwap {k l : Nat} (v : Fin k→OrdVal.{u}) (w : Fin l→OrdVal.{u}) (j : Fin l) :
    multiplicityRank w v (.inl j)=multiplicityRank v w (.inr j) := by
  unfold multiplicityRank countBelow tagValue
  simp [List.filter_append,Nat.add_comm]

noncomputable def flatCollapse (g n : Nat) : OrdinalAnalysis.OrdinaryBH.MinimalCollapse (S.{u} g n)
    OrdinalAnalysis.OrdinaryBH.omegaOneOrder.{u} :=
  ordinaryCollapse g n

set_option backward.isDefEq.respectTransparency false in
theorem numericLessDenotes (g n : Nat) {t s : IndexedOrdinalTerm (flatSignature g n)}
    {x y : OrdVal.{u}} (ht : Denotes (flatAlphabet g n) (flatCollapse g n) t x)
    (hs : Denotes (flatAlphabet g n) (flatCollapse g n) s y) :
    numericLess (numericTreeCode t) (numericTreeCode s) ↔ x<y := by
  generalize hn : numericTreeCode t+numericTreeCode s=N
  induction N using Nat.strongRecOn generalizing t s x y with
  | ind N ih=>
    cases ht with
    | var e=>exact nomatch e
    | app r xs v x hr hxs hex=>
      cases hs with
      | var e=>exact nomatch e
      | app s ys w y hs hys hey=>
        obtain ⟨hv,ev⟩:=applySome (flatAlphabet g n) (flatCollapse g n) r hr v x hex
        obtain ⟨hw,ew⟩:=applySome (flatAlphabet g n) (flatCollapse g n) s hs w y hey
        have hxi (i : Fin (labelArity r)):=numericTreeChildLt r xs i
        have hyj (j : Fin (labelArity s)):=numericTreeChildLt s ys j
        have cross (i : Fin (labelArity r)) (j : Fin (labelArity s)) :
            numericLess (numericTreeCode (xs i)) (numericTreeCode (ys j))↔v i<w j :=
          ih _ (by have :=hxi i;have :=hyj j;omega) (hxs i) (hys j) rfl
        have rev (i : Fin (labelArity r)) (j : Fin (labelArity s)) :
            numericLess (numericTreeCode (ys j)) (numericTreeCode (xs i))↔w j<v i :=
          ih _ (by have :=hxi i;have :=hyj j;omega) (hys j) (hxs i) rfl
        have left (i : Fin (labelArity r)) :
            numericLess (numericTreeCode (xs i)) (numericTreeCode (.app s ys))↔v i<y :=
          ih _ (by have :=hxi i;omega) (hxs i) (.app s ys w y hs hys hey) rfl
        have right (j : Fin (labelArity s)) :
            numericLess (numericTreeCode (ys j)) (numericTreeCode (.app r xs))↔w j<x :=
          ih _ (by have :=hyj j;omega) (hys j) (.app r xs v x hr hxs hex) rfl
        change numericLess (indexedNodeCode r (List.ofFn (fun i=>numericTreeCode (xs i))))
          (indexedNodeCode s (List.ofFn (fun j=>numericTreeCode (ys j)))) ↔ _
        rw [bhCompareRuleExact]
        unfold BHRule
        rw [crossRankVector _ _ v w hv rev,crossRankVector _ _ w v hw (fun j i=>cross i j)]
        have er : (List.ofFn (fun j=>multiplicityRank w v (.inl j)))=List.ofFn (fun j=>multiplicityRank v w (.inr j)) :=
          congrArg List.ofFn (funext fun j=>multiplicitySwap v w j)
        rw [er]
        have pair:=multiplicityDecision (flatDecision g n) r s hr hs v w hv hw
        simp only [flatDecision,flatBeforeAt,decide_eq_true_eq] at pair
        have hleft : (∀ a∈List.ofFn (fun i=>numericTreeCode (xs i)),numericLess a (indexedNodeCode s (List.ofFn (fun j=>numericTreeCode (ys j))))) ↔ ∀ i,v i<y := by
          constructor
          · intro h i;exact (left i).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
          · intro h a ha
            obtain ⟨i,e⟩:=List.mem_ofFn.mp ha
            rw [←e];exact (left i).mpr (h i)
        have hright : (∃ b∈List.ofFn (fun j=>numericTreeCode (ys j)),¬numericLess b (indexedNodeCode r (List.ofFn (fun i=>numericTreeCode (xs i))))) ↔ ∃ j,¬w j<x := by
          constructor
          · rintro ⟨b,hb,h⟩
            obtain ⟨j,e⟩:=List.mem_ofFn.mp hb
            exact ⟨j,fun h'=>h (e ▸ (right j).mpr h')⟩
          · rintro ⟨j,h⟩
            exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,fun h'=>h ((right j).mp h')⟩
        have tr := (tupleRule (flatCollapse g n) ((flatAlphabet g n).decode r hr)
          ((flatAlphabet g n).decode s hs) v w hv hw).symm
        rw [ev,ew] at tr
        exact (or_congr (and_congr pair hleft) hright).trans tr

theorem numericLegalDenotes (g n : Nat) {t : IndexedOrdinalTerm (flatSignature g n)} {x : OrdVal.{u}}
    (ht : Denotes (flatAlphabet g n) (flatCollapse g n) t x) :
    numericLegal g n (numericTreeCode t) := by
  induction ht with
  | var e=>exact nomatch e
  | app r xs v x hr hxs hex ih=>
    obtain ⟨hv,ev⟩:=applySome (flatAlphabet g n) (flatCollapse g n) r hr v x hex
    change numericLegal g n (indexedNodeCode r (List.ofFn (fun i=>numericTreeCode (xs i))))
    apply (numericLegalNodeExact _ _ _ _).mpr
    refine ⟨hr,by simp [flatSignature],?_,?_⟩
    · intro i hi j hj hij
      simp only [List.length_ofFn] at hi hj
      have e₁ : ((List.ofFn (fun i=>numericTreeCode (xs i)))[i]?).getD 0=
          numericTreeCode (xs ⟨i,hi⟩) := by simp [hi]
      have e₂ : ((List.ofFn (fun i=>numericTreeCode (xs i)))[j]?).getD 0=
          numericTreeCode (xs ⟨j,hj⟩) := by simp [hj]
      rw [e₁,e₂]
      exact (numericLessDenotes g n (hxs ⟨i,hi⟩) (hxs ⟨j,hj⟩)).mpr (hv hij)
    · intro a ha
      obtain ⟨i,e⟩:=List.mem_ofFn.mp ha
      rw [←e]
      exact ih i

set_option backward.isDefEq.respectTransparency false in
theorem numericLegalReadback (g n a : Nat) (ha : numericLegal g n a) :
    ∃ t : IndexedOrdinalTerm (flatSignature g n),∃ x : OrdVal.{u},
      numericTreeCode t=a ∧ Denotes (flatAlphabet g n) (flatCollapse g n) t x := by
  induction a using Nat.strongRecOn with
  | ind a ih=>
    let r:=(decode (a-1)).1
    let w:=unpack (decode (a-1)).2
    have e:=indexedNodeRecode (numericLegalNotZero ha)
    change indexedNodeCode r w=a at e
    have h := (numericLegalNodeExact g n r w).mp (e.symm ▸ ha)
    have ex (i : Fin (labelArity r)) :
      ∃ t : IndexedOrdinalTerm (flatSignature g n),∃ x : OrdVal.{u},
        numericTreeCode t=(w[i.val]?).getD 0 ∧ Denotes (flatAlphabet g n) (flatCollapse g n) t x := by
      have hi : i.val<w.length:=h.2.1 ▸ i.isLt
      rw [List.getElem?_eq_getElem hi,Option.getD_some]
      have hm:=List.getElem_mem hi
      have lt:=indexedChildLt (l:=r) hm
      rw [e] at lt
      exact ih _ lt (h.2.2.2 _ hm)
    let xs (i : Fin (labelArity r)):=Classical.choose (ex i)
    let v (i : Fin (labelArity r)) : OrdVal.{u}:=Classical.choose (Classical.choose_spec (ex i))
    have hc (i : Fin (labelArity r)) : numericTreeCode (xs i)=(w[i.val]?).getD 0 :=
      (Classical.choose_spec (Classical.choose_spec (ex i))).1
    have hd (i : Fin (labelArity r)) : Denotes (flatAlphabet g n) (flatCollapse g n) (xs i) (v i) :=
      (Classical.choose_spec (Classical.choose_spec (ex i))).2
    have hv : StrictMono v := by
      intro i j hij
      apply (numericLessDenotes g n (hd i) (hd j)).mp
      rw [hc,hc]
      exact h.2.2.1 i.val (h.2.1 ▸ i.isLt) j.val (h.2.1 ▸ j.isLt) hij
    let x := (flatCollapse g n).theta (((prefixFunctor.{u+1} g n).map (tupleEmbed v hv)).embed
      ((flatAlphabet g n).decode r h.1).val)
    have hden : Denotes (flatAlphabet g n) (flatCollapse g n) (.app r xs) x :=
      @IndexedOrdinalInterpretation.Denotes.app (flatAlphabet g n).signature OrdVal
        (interpretation (flatAlphabet g n) (flatCollapse g n)) Empty (fun e=>nomatch e)
        r xs v x h.1 hd (applyExact (flatAlphabet g n) (flatCollapse g n) r h.1 v hv)
    refine ⟨.app r xs,x,?_,hden⟩
    change indexedNodeCode r (List.ofFn (fun i=>numericTreeCode (xs i)))=a
    rw [←e]
    congr 1
    apply List.ext_getElem (by simp [h.2.1])
    intro i hi hj
    simp only [List.getElem_ofFn]
    rw [hc,List.getElem?_eq_getElem hj,Option.getD_some]

theorem numericLegalRawIff (g n a : Nat) :
    numericLegal g n a ↔ ∃ t : IndexedOrdinalTerm (flatSignature g n),∃ x : OrdVal.{u},
      numericTreeCode t=a∧Denotes (flatAlphabet g n) (flatCollapse g n) t x :=
  ⟨numericLegalReadback g n a,fun ⟨t,x,eq,hd⟩=>eq ▸ numericLegalDenotes g n hd⟩

def numericHostOrder (g n : Nat) : Order Nat where
  legal:=numericLegal g n
  before:=numericLess

noncomputable def encodeNumeric (g n : Nat) (t : (hostOrder (flatAlphabet.{u} g n) (flatCollapse g n)).Carrier) :
    (numericHostOrder g n).Carrier :=
  ⟨numericTreeCode t.val,numericLegalDenotes g n (valueDenotes _ _ t)⟩

theorem encodeNumericExact (g n : Nat) (t s : (hostOrder (flatAlphabet.{u} g n) (flatCollapse g n)).Carrier) :
    (numericHostOrder g n).lt (encodeNumeric g n t) (encodeNumeric g n s) ↔
      (hostOrder (flatAlphabet g n) (flatCollapse g n)).lt t s :=
  (numericLessDenotes g n (valueDenotes _ _ t) (valueDenotes _ _ s)).trans (comparison _ _ t s).symm

set_option backward.isDefEq.respectTransparency false in
theorem encodeNumericInjective (g n : Nat) : Function.Injective (encodeNumeric.{u} g n) := by
  intro t s he
  have e:numericTreeCode t.val=numericTreeCode s.val:=congrArg Subtype.val he
  apply valueInjective (flatAlphabet g n) (flatCollapse g n)
  rcases lt_trichotomy (value (flatAlphabet g n) (flatCollapse g n) t)
      (value (flatAlphabet g n) (flatCollapse g n) s) with h|h|h
  · have hl:=(numericLessDenotes g n (valueDenotes _ _ t) (valueDenotes _ _ s)).mpr h
    change numericLess (numericTreeCode t.val) (numericTreeCode s.val) at hl
    rw [←e] at hl
    exact False.elim (lt_irrefl _ ((numericLessDenotes g n (valueDenotes _ _ t) (valueDenotes _ _ t)).mp hl))
  · exact h
  · have hl:=(numericLessDenotes g n (valueDenotes _ _ s) (valueDenotes _ _ t)).mpr h
    change numericLess (numericTreeCode s.val) (numericTreeCode t.val) at hl
    rw [e] at hl
    exact False.elim (lt_irrefl _ ((numericLessDenotes g n (valueDenotes _ _ s) (valueDenotes _ _ s)).mp hl))

theorem encodeNumericSurjective (g n : Nat) : Function.Surjective (encodeNumeric.{u} g n) := by
  intro a
  obtain ⟨t,x,e,hd⟩:=(numericLegalRawIff.{u} g n a.val).mp a.property
  exact ⟨⟨t,⟨x,hd⟩⟩,Subtype.ext e⟩

noncomputable def numericIso (g n : Nat) :
    RelIso (hostOrder (flatAlphabet.{u} g n) (flatCollapse g n)).lt (numericHostOrder g n).lt where
  toEquiv:=Equiv.ofBijective (encodeNumeric g n) ⟨encodeNumericInjective g n,encodeNumericSurjective g n⟩
  map_rel_iff':=encodeNumericExact g n _ _

noncomputable def numericCanonicalIso (g n : Nat) :
    RelIso (numericHostOrder g n).lt
      (fun a b : Set.Iio (endpoint (flatAlphabet.{u} g n) (flatCollapse g n))=>a.val<b.val) :=
  (numericIso g n).symm.trans
    (canonicalIso (flatAlphabet g n) (flatCollapse g n)
      ((prefixSpec g n).preserves.wf _ OrdinalAnalysis.OrdinaryBH.omegaOneWF))

theorem numericWF (g n : Nat) : WellFounded (numericHostOrder g n).lt := by
  have iso:=numericIso.{0} g n
  apply Subrelation.wf (r:=fun x y=>
    (hostOrder (flatAlphabet.{0} g n) (flatCollapse g n)).lt (iso.symm x) (iso.symm y))
  · intro a b h
    exact iso.symm.map_rel_iff.mpr h
  · exact InvImage.wf iso.symm (hostWF _ _)

/-- Merely changing canonical trace receipts leaves the generated
ordinary values unchanged. Both alphabets name every full trace. -/
theorem imageAlphabetTransfer {F : OrderFunctor.{u+1}} {S : FiniteSupport F}
    (L M : Alphabet S) (C : OrdinalAnalysis.OrdinaryBH.MinimalCollapse S OrdinalAnalysis.OrdinaryBH.omegaOneOrder.{u})
    {x : OrdVal.{u}} (h : Image L C x) : Image M C x := by
  obtain ⟨t,ht⟩:=h
  induction ht with
  | var e=>exact nomatch e
  | app r args v x hr children eq ih=>
    obtain ⟨hv,e⟩:=applySome L C r hr v x eq
    rw [←e]
    apply imageClosed M C
    intro y hy
    obtain ⟨i,_,ei⟩:=(S.natural (tupleEmbed v hv) (L.decode r hr).val y).mp hy
    exact ei ▸ ih i.down

theorem flatEndpointExact (g n : Nat) :
    endpoint (flatAlphabet.{u} g n) (flatCollapse g n)=endpoint (alphabet.{u} g n) (ordinaryCollapse g n) := by
  let L:=flatAlphabet.{u} g n
  let M:=alphabet.{u} g n
  let C:=ordinaryCollapse.{u} g n
  have wf:= (prefixSpec.{u+1} g n).preserves.wf _ OrdinalAnalysis.OrdinaryBH.omegaOneWF
  change endpoint L C=endpoint M C
  have le (A B : Alphabet (S.{u} g n)) : endpoint A C≤endpoint B C := by
    by_contra h
    have lt : endpoint B C<endpoint A C:=lt_of_not_ge h
    obtain ⟨t,ht⟩:=(valueRange A C wf _).mpr lt
    obtain ⟨s,hs⟩:=imageAlphabetTransfer A B C (show Image A C (value A C t) from ⟨t.val,valueDenotes A C t⟩)
    let z : (hostOrder B C).Carrier := ⟨s,⟨value A C t,hs⟩⟩
    have he:=(interpretation B C).denotesUnique (valueDenotes B C z) hs
    have vex : (value B C z).val=endpoint B C:=(congrArg Subtype.val he).trans ht
    exact lt_irrefl _ ((valueRange B C wf _).mp ⟨z,vex⟩)
  exact le_antisymm (le L M) (le M L)

noncomputable def numericOriginalIso (g n : Nat) :
    RelIso (numericHostOrder g n).lt
      (fun a b : Set.Iio (endpoint (alphabet.{u} g n) (ordinaryCollapse g n))=>a.val<b.val) := by
  rw [←flatEndpointExact]
  exact numericCanonicalIso g n

#print axioms numericLessDenotes
#print axioms numericLegalRawIff
#print axioms numericCanonicalIso
#print axioms numericWF
#print axioms flatEndpointExact
#print axioms numericOriginalIso
end NativeLongAsk.OrderSemantic.OpenAggregate
