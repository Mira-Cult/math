import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PrependCoherence
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open ClassicalBuchholz.GeneralNumeric
open Aperture.Bridge Aperture.Code Aperture.Batch
open OrderFormation OrderGradedTyping IterativeCollapseTypes

theorem DecoratedCoherent.unique {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat}
    {i : Nat} {d e : Decorated} (h : DecoratedCoherent C q i d) (k : DecoratedCoherent C q i e) : d=e := by
  induction h generalizing e with
  | leaf i hi h=>
    cases k with
    | leaf=>rfl
    | succ i μ t hi hk ht=>rw [h] at hk;cases hk
    | limit i f ds hi hk ht=>rw [h] at hk;cases hk
  | succ i μ d hi h hd ih=>
    cases k with
    | leaf i hi hk=>rw [h] at hk;cases hk
    | succ i μ' e hi hk he=>
      rw [h] at hk
      cases hk
      rw [ih he]
    | limit i f ds hi hk ht=>rw [h] at hk;cases hk
  | limit i f ds hi h hd ih=>
    cases k with
    | leaf i hi hk=>rw [h] at hk;cases hk
    | succ i μ' e hi hk he=>rw [h] at hk;cases hk
    | limit i f' es hi hk he=>
      rw [h] at hk
      cases hk
      congr
      funext n
      exact ih n (he n)

noncomputable def chosenIndexTree {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {idx : Term}
    (h : IndexTreeRep C q g idx) (i : Nat) : Decorated :=
  if hi:I.valid i=true then Classical.choose (h i hi (NativeLongAsk.numeral i) (canonicalNumRep i)) else .leaf I.bottom

theorem chosenIndexTreeCoherent {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {idx : Term}
    (h : IndexTreeRep C q g idx) {i : Nat} (hi : I.valid i=true) :
    DecoratedCoherent C q i (chosenIndexTree h i) := by
  unfold chosenIndexTree
  rw [dite_eq_left hi]
  exact (Classical.choose_spec (h i hi _ (canonicalNumRep i))).1

theorem chosenIndexTreeRep {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {g : Nat} {idx : Term}
    (h : IndexTreeRep C q g idx) {i : Nat} (hi : I.valid i=true) (t : Term) (ht : NumRep i t) :
    JRep g (chosenIndexTree h i) (.app idx t) := by
  obtain ⟨d,hd,hr⟩:=h i hi t ht
  rw [←DecoratedCoherent.unique hd (chosenIndexTreeCoherent h hi)]
  exact hr

theorem normalizedPrependPresentationMask {I : Index} (e : Encoding I) (P : PRIndexPresentation I)
    (h : I.bottom=1) : (prependNormalizedPresentation e P).valid=prependTopValid P.valid 1 := by
  change prependTopValid P.valid I.bottom=_
  rw [h]

theorem normalizedPrependPresentationCmp {I : Index} (e : Encoding I) (P : PRIndexPresentation I)
    (h : I.bottom=1) : (prependNormalizedPresentation e P).cmp=prependTopCmp P.cmp P.valid 1 := by
  change pad (prependTopRawCmp P.cmp) (prependTopValid P.valid I.bottom)=_
  rw [h]
  rfl

theorem normalizedPrependMaskPos {I : Index} (e : Encoding I) (P : PRIndexPresentation I)
    (h : I.bottom=1) {n : Nat} (hn : (swapIndex (prependIndex I)).valid n=true) :
    unary (prependTopValid P.valid 1) n=1 := by
  rw [←normalizedPrependPresentationMask e P h]
  exact ((prependNormalizedPresentation e P).validExact n).mpr hn

theorem prependOneViewTreeRep {I : Index} (C : CoherentTags I) (e : Encoding I) (P : PRIndexPresentation I)
    (h : I.bottom=1) (q : Nat→Nat→Nat) {g : Nat} (v : IndexView g [] [])
    (hi : IndexTreeRep C q g v.lookup.term)
    (hm : MaskRep (unary P.valid) v.mask.term) (hc : CmpRep (test P.cmp) v.cmp.term)
    (bit : ∀ a,unary P.valid a=0∨unary P.valid a=1) :
    IndexTreeRep (normalizedPrependCoherent C e) (prependCover q) g (prependOneView v).lookup.term := by
  let d:=chosenIndexTree hi
  have lr : ∀ n,unary P.valid n≠0→∀ t,NumRep n t→JRep g (d n) (.app v.lookup.term t) := by
    intro n hn t ht
    have h1:unary P.valid n=1:=(bit n).resolve_left hn
    exact chosenIndexTreeRep hi ((P.validExact n).mp h1) t ht
  have hbottom : unary P.valid 1≠0 := by
    have e0:unary P.valid I.bottom=1:=(P.validExact I.bottom).mpr C.bottomValid
    rw [h] at e0
    simp [e0]
  intro n hn t ht
  have hr:=prependLookupRep v P.valid P.cmp d hm hc hbottom lr n t ht
  have hp:=normalizedPrependMaskPos e P h hn
  rcases normalizedPrependValidCases C h n hn with eq|⟨a,ha,eq⟩
  · subst n
    refine ⟨.leaf prependBottom,.leaf _ (normalizedPrependBottomValid I) (normalizedPrependBottomKind C e),?_⟩
    simpa [prependTreeAt,hp] using hr
  · subst n
    have hne:shiftedLabel a≠prependBottom:=by
      intro eq
      rw [shiftedLabelCode h,prependBottomCode] at eq
      have ee:=congrArg swapCode eq
      rw [swap_code_involutive,swap_code_involutive] at ee
      exact newBottomNotImage I a ee.symm
    refine ⟨prependTree (d a),prependTreeCoherent C e h q (chosenIndexTreeCoherent hi ha),?_⟩
    simpa [prependTreeAt,hp,hne,unshiftedShifted] using hr

#print axioms DecoratedCoherent.unique
#print axioms prependOneViewTreeRep
end NativeLongAsk.IterativeCollapseTerms
