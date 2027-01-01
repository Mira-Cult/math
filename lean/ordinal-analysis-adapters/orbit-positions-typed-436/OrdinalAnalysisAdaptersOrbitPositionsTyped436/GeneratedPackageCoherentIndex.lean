import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedPackageIndexAnswer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)
open OrderFormation OrderGradedTyping IterativeCollapseTypes

def validNumeral (I : Index) (a : Nat) : Nat := if I.valid a then 1 else 0
def beforeNumeral (I : Index) (a b : Nat) : Nat := if I.before a b then 1 else 0

theorem DecoratedCoherent.validLabels {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat} {a : Nat} {d : Decorated}
    (h : DecoratedCoherent C q a d) : ValidLabels (validNumeral I) d := by
  induction h with
  | leaf i hi h=>simp [ValidLabels,validNumeral,hi]
  | succ i μ d hi h hc ih=>exact ⟨by simp [validNumeral,hi],ih⟩
  | limit i f ds hi h hc ih=>exact ⟨by simp [validNumeral,hi],ih⟩

theorem containsNumeral {I : Index} {a b : Nat} (hb : I.valid b=true) (h : TagLe I b a) :
    containsValue (validNumeral I) (beforeNumeral I) a b=1 := by
  rcases h with e|lt
  · subst b; simp [containsValue,validNumeral,hb]
  · simp [containsValue,validNumeral,hb,beforeNumeral,lt]

theorem DecoratedCoherent.lookupPath {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat}
    (e : Encoding I) (S : ImmediateSuccessors C) (hq : HasTagCover C q) {a : Nat} {d : Decorated}
    (h : DecoratedCoherent C q a d) (b : Nat) (hb : I.valid b=true) (hle : TagLe I b a) :
    ∃ t,DecoratedCoherent C q b t ∧ LookupPath (validNumeral I) (beforeNumeral I) d b t := by
  induction h generalizing b with
  | leaf i hi h=>
    rcases hle with rfl|hl
    · exact ⟨_,.leaf _ hi h,.root _ (by simp [validNumeral,Decorated.tag,hi])⟩
    · have eq:=C.zeroExact i hi h
      subst i
      rcases C.min b hb with rfl|hmin
      · exact False.elim (tagIrrefl e C.bottomValid hl)
      · exact False.elim (tagAsymm e C.bottomValid hb hmin hl)
  | succ i μ d hi h hc ih=>
    rcases hle with rfl|hl
    · exact ⟨_,.succ _ _ _ hi h hc,.root _ (by simp [validNumeral,Decorated.tag,hi])⟩
    · obtain ⟨t,ht,hlp⟩:=ih b hb (S.cover i μ hi h b hb hl)
      have ne:b≠i:=fun e' => tagIrrefl e hi (e' ▸ hl)
      exact ⟨t,ht,.succ (by rw [containsNumeral hb (.inr hl)];decide) ne hlp⟩
  | limit i f ds hi h hc ih=>
    rcases hle with rfl|hl
    · exact ⟨_,.limit _ _ _ hi h hc,.root _ (by simp [validNumeral,Decorated.tag,hi])⟩
    · obtain ⟨t,ht,hlp⟩:=ih (q i b) b hb (.inr (hq i f hi h b hb hl))
      have ne:b≠i:=fun e' => tagIrrefl e hi (e' ▸ hl)
      exact ⟨t,ht,.limit (by rw [containsNumeral hb (.inr hl)];decide) ne hlp⟩

theorem containsNumeralAt {I : Index} {a b : Nat} (R : Nat→Nat→Nat)
    (hr : ∀ i j,I.valid i=true→I.valid j=true→R i j=beforeNumeral I i j)
    (hb : I.valid b=true) (ha : I.valid a=true) (h : TagLe I b a) :
    containsValue (validNumeral I) R a b=1 := by
  rcases h with e|lt
  · subst b; simp [containsValue,validNumeral,hb]
  · unfold containsValue
    rw [show R b a=beforeNumeral I b a from hr b a hb ha]
    simp [validNumeral,hb,beforeNumeral,lt]

theorem DecoratedCoherent.lookupPathWith {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat}
    (e : Encoding I) (S : ImmediateSuccessors C) (hq : HasTagCover C q) (R : Nat→Nat→Nat)
    (hr : ∀ i j,I.valid i=true→I.valid j=true→R i j=beforeNumeral I i j) {a : Nat} {d : Decorated}
    (h : DecoratedCoherent C q a d) (b : Nat) (hb : I.valid b=true) (hle : TagLe I b a) :
    ∃ t,DecoratedCoherent C q b t ∧ LookupPath (validNumeral I) R d b t := by
  induction h generalizing b with
  | leaf i hi h=>
    rcases hle with rfl|hl
    · exact ⟨_,.leaf _ hi h,.root _ (by simp [validNumeral,Decorated.tag,hi])⟩
    · have eq:=C.zeroExact i hi h
      subst i
      rcases C.min b hb with rfl|hmin
      · exact False.elim (tagIrrefl e C.bottomValid hl)
      · exact False.elim (tagAsymm e C.bottomValid hb hmin hl)
  | succ i μ d hi h hc ih=>
    rcases hle with rfl|hl
    · exact ⟨_,.succ _ _ _ hi h hc,.root _ (by simp [validNumeral,Decorated.tag,hi])⟩
    · obtain ⟨t,ht,hlp⟩:=ih b hb (S.cover i μ hi h b hb hl)
      have ne:b≠i:=fun e' => tagIrrefl e hi (e' ▸ hl)
      exact ⟨t,ht,.succ (by rw [containsNumeralAt R hr hb hi (.inr hl)];decide) ne hlp⟩
  | limit i f ds hi h hc ih=>
    rcases hle with rfl|hl
    · exact ⟨_,.limit _ _ _ hi h hc,.root _ (by simp [validNumeral,Decorated.tag,hi])⟩
    · obtain ⟨t,ht,hlp⟩:=ih (q i b) b hb (.inr (hq i f hi h b hb hl))
      have ne:b≠i:=fun e' => tagIrrefl e hi (e' ▸ hl)
      exact ⟨t,ht,.limit (by rw [containsNumeralAt R hr hb hi (.inr hl)];decide) ne hlp⟩

/-- The generated package's literal selected `childIndex` field returns
an actual coherent decorated subtree at every admitted coordinate, not
merely a matching tag or a code for a promising child. -/
theorem generatedCoherentLookup {g : Nat} {I : Index} {C : CoherentTags I} {q : Nat→Nat→Nat}
    (e : Encoding I) (S : ImmediateSuccessors C) (hq : HasTagCover C q)
    (valid : Tm g [] [] ValidTy) (before : Tm g [] [] BeforeTy)
    (hp : MaskRep (validNumeral I) valid.term) (hr : CmpRep (beforeNumeral I) before.term)
    (tree : Tm g [] [] J) {a : Nat} {d : Decorated} (hc : DecoratedCoherent C q a d) (r : JRep g d tree.term)
    (b : Nat) (hb : I.valid b=true) (hle : TagLe I b a) (k : Tm g [] [] CN) (hk : NumRep b k.term) :
    ∃ t,DecoratedCoherent C q b t ∧ JRep g t (childIndex (generatedPackage tree valid before) k).term := by
  obtain ⟨t,ht,hl⟩:=hc.lookupPath e S hq b hb hle
  refine ⟨t,ht,?_⟩
  rw [rawChildIndexTerm]
  exact (generatedPackageIndex valid before _ _ hp hr tree d r).read hc.validLabels b t hl k.term hk

#print axioms generatedCoherentLookup
end NativeLongAsk.IterativeCollapseTerms
