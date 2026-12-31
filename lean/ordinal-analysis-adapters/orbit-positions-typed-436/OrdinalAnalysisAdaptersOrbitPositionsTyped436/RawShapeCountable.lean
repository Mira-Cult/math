import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawShapeInterpretation
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CanonicalDecoration
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeLongAsk.OrderSemantic.OrbitPosition
variable {I : Index} (C : CoherentTags I) (wf : WellFounded (@beforeTag I)) (e : Encoding I) (G : GreatestTag I)

theorem outerBoundTrans (e : Encoding I) (a b : Tags I) (t : RawTerm) (h : a=b∨beforeTag a b)
    (hl : rawLabels I t) (ht : OuterBound (I:=I) a.val t) : OuterBound (I:=I) b.val t := by
  rcases h with h|h
  · subst b; exact ht
  · induction t with
    | zero=>trivial
    | cons i x t ix it=>
      refine ⟨?_,it hl.2.2 ht.2⟩
      rcases ht.1 with hi|hi
      · exact .inr (hi.symm ▸ h)
      · exact .inr (tagTrans e hl.1 a.property b.property hi h)

theorem outerBoundHead (e : Encoding I) (i : Nat) (a t : RawTerm) (h : rawLegal I (.cons i a t)=true) : OuterBound (I:=I) i (.cons i a t) := by
  induction t generalizing i a with
  | zero=>exact ⟨.inl rfl,trivial⟩
  | cons j b u ib iu=>
    have hl:=rawLegalLabels _ h
    simp [rawLegal,headOK] at h
    have ij : (⟨j,hl.2.2.1⟩:Tags I)=⟨i,hl.1⟩ ∨ beforeTag (⟨j,hl.2.2.1⟩:Tags I) (⟨i,hl.1⟩:Tags I):=by
      rcases h.2 with ht|ht
      · exact .inr ht
      · exact .inl (Subtype.ext ht.1)
    have hb:=iu j b (by simp [rawLegal] at h ⊢; exact h.1.1.2)
    exact ⟨.inl rfl,outerBoundTrans e ⟨j,hl.2.2.1⟩ ⟨i,hl.1⟩ _ ij hl.2.2 hb⟩

theorem countableBound (e : Encoding I) (t : RawTerm) (ha : rawLegal I t=true) (hc : countable I t=true) : OuterBound (I:=I) I.bottom t := by
  cases t with
  | zero=>trivial
  | cons i a t=>
    simp [countable] at hc
    subst i
    exact outerBoundHead e _ _ _ ha

theorem countableShapeRaw (e : Encoding I)
    (x : RawTree {c:Tags I // beforeTag c (⟨I.bottom,C.bottomValid⟩:Tags I)} (fun c=>ClassTree wf c.val))
    (t : RawTerm) (h : shapeRaw C wf ⟨I.bottom,C.bottomValid⟩ (fun c _=>RawShape C wf c) x t)
    (ha : rawLegal I t=true) (hc : countable I t=true) : CountableShape C t x := by
  induction x generalizing t with
  | zero=>
    change t=.zero at h
    subst t; exact .zero
  | succ x ih=>
    change domain C t=.successor ∧ _ at h
    exact .succ ha hc h.1 (ih _ h.2 (legalBranch C e _ ha _ (by rw [h.1];trivial) trivial) (countableNumericalBranch C _ hc 0))
  | num f ih=>
    change domain C t=.numeric ∧ _ at h
    exact .num ha hc h.1 (fun n=>ih n _ (h.2 n) (legalBranch C e _ ha _ (by rw [h.1];trivial) trivial) (countableNumericalBranch C _ hc n))
  | high b f ih=>
    exfalso
    rcases C.min b.val.val b.val.property with he|hl
    · have hb : I.before b.val.val I.bottom=true := b.property
      rw [he] at hb
      exact tagIrrefl e C.bottomValid hb
    · exact tagAsymm e C.bottomValid b.val.property hl b.property

theorem interpCountableShape (t : RawTerm) (ha : rawLegal I t=true) (hc : countable I t=true) :
    CountableShape C t ((interpRaw C wf e G ⟨I.bottom,C.bottomValid⟩ t).unroll wf) :=
  countableShapeRaw C wf e _ _ ((rawShapeEq C wf _ _ _).mp
    (interpShape C wf e G _ _ (rawLegalLabels _ ha) (countableBound e t ha hc))) ha hc

#print axioms interpCountableShape
end NativeLongAsk.IterativeCollapseTerms.Abstract
