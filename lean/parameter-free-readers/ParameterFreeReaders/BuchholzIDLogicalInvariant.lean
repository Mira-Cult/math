import ParameterFreeReaders.BuchholzIDLogicalSubstituteHead
import ParameterFreeReaders.BuchholzIDLegalCompiler

namespace ParameterFreeReaders.Buchholz.ID

/-- G: preservation of the actual logical sequent and validity by
exposing any finite valid closed proof, including the five stores. -/
theorem Proof.exposeGood (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    (h : Proof) (hv : LogicalValid B truth h) (hc : h.closed) :
    (h.expose B truth).good B truth (h.sequent B) := by
  induction h with
  | ax | conj | disj | all | ex | closure | ind | least =>
    exact Proof.initialHeadBase B hB truth _ hv hc trivial
  | J C n h ih =>
    simp only [Proof.closed,Proof.free,List.append_eq_nil_iff] at hc
    exact Exposure.good_invert B truth (h.sequent B) (h.expose B truth) C n hv.1
      (by cases C <;> exact hv.2.1) hc.1 (ih hv.2.2 hc.2) (h.exposeComplete B truth)
  | R C x y ix iy =>
    simp only [Proof.closed,Proof.free,List.append_eq_nil_iff] at hc
    cases har : C.isArithmetic
    · have hC : C.complexCut := by
        rcases hv.1 with h|h
        · exact h
        · cases C <;> simp_all [Formula.arithmeticLiteral,Formula.isArithmetic]
      simp only [Proof.expose,har,Bool.false_eq_true,↓reduceIte]
      exact Exposure.good_reduce B truth (y.sequent B) (y.expose B truth) C x hC
        hc.1.1 hv.2.1 hc.1.2 (iy hv.2.2 hc.2) (y.exposeComplete B truth)
    · simp only [Proof.expose,har,↓reduceIte,Exposure.good]
      refine ⟨⟨hv.1,hc.1.1⟩,fun _ h=>False.elim (by cases h),?_⟩
      intro n q hp
      cases n with
      | zero =>
        have he : x=q := Option.some.inj hp
        subst q
        refine ⟨hv.2.1,hc.1.2,?_⟩
        intro a ha
        by_cases h : a=C
        · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr h))
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
            (Sequent.mem_remove.mpr ⟨ha,by simpa using h⟩))))
      | succ n =>
        cases n with
        | zero =>
          have he : y=q := Option.some.inj hp
          subst q
          refine ⟨hv.2.2,hc.2,?_⟩
          intro a ha
          by_cases h : a=C.neg
          · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr h))
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
              (Sequent.mem_remove.mpr ⟨ha,by simpa using h⟩))))
        | succ n => cases hp
  | E h ih =>
    exact Exposure.good_degreeReduce B truth (h.sequent B) (h.expose B truth) (ih hv hc)
      (h.exposeCutChildren B truth)
  | D i h ih =>
    refine Exposure.good_collapse B truth (h.sequent B) (h.expose B truth) i
      (ih hv.2.2 hc) hv.2.1 ?_ ?_
    · have hd := h.exposeDegreeLE B truth
      rw [hv.1] at hd
      omega
    · exact h.exposeChildDegreeBound B truth 0 (by simp [hv.1])
  | S i F Pi h ih =>
    simp only [Proof.closed,Proof.free,List.append_eq_nil_iff] at hc
    let c : ReplaceContext := ⟨i,F,Pi⟩
    have hctx : c.logical := by
      refine ⟨hv.1,hc.1.1,hv.2.1,?_⟩
      intro p hp
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro v hh
      have hm : v∈Pi.free := List.mem_flatMap.mpr ⟨p,hp,hh⟩
      rw [hc.1.2] at hm
      cases hm
    have hv' := hv.2.2.2
    have hgood := ih hv' hc.2
    obtain ⟨q,rfl,hd,hp,hq⟩ := hv.2.2.1
    exact Exposure.good_substitute B hB truth _ _ c hctx hp hgood
      (Proof.collapsedChildrenShape B truth i q)
      (Proof.headReady B truth (.D i q))
      (Proof.exposeComplete B truth (.D i q))
      (by have he := (Proof.D i q).exposeDegreeLE B truth
          change (q.expose B truth |>.collapse i).degree≤q.degree at he
          rw [hd] at he
          exact Nat.eq_zero_of_le_zero he)

/-- Logical children restrict high callbacks to the true logical
index class, not the raw source-ordinal witness class. -/
def Exposure.logicalChildren (B : Bank) (truth : Nat → List Nat → Bool)
    (P : Proof → Prop) : Exposure → Prop
  | .ax _ => True
  | .rep q => P q
  | .ordinary _ p => ∀ n q,p n=some q → P q
  | .high i _ s _ p => P s ∧ ∀ q,LogicalIndex B truth i q → P (p q)

theorem Exposure.good_children {B : Bank} {truth : Nat → List Nat → Bool} {Γ : Sequent}
    (e : Exposure) (hg : e.good B truth Γ) :
    e.logicalChildren B truth (fun q=>LogicalValid B truth q ∧ q.closed) := by
  cases e with
  | ax => trivial
  | rep q => exact ⟨hg.1,hg.2.1⟩
  | ordinary r p => exact fun n q h=>⟨(hg.2.2 n q h).1,(hg.2.2 n q h).2.1⟩
  | high i a s E p => exact ⟨⟨hg.2.1.1,hg.2.1.2.1⟩,fun q hq=>⟨(hg.2.2 q hq).1,(hg.2.2 q hq).2.1⟩⟩

/-- I: the literal outer D wrapper has only strictly lower high heads,
and all logical immediate children again belong to its same logical
index class. No claim of this form is made about arbitrary degree-zero
positive finite terms. -/
theorem Proof.indexExposed (B : Bank) (hB : B.scoped) (truth : Nat → List Nat → Bool)
    {i : Nat} {h : Proof} (hh : LogicalIndex B truth i h) :
    (h.expose B truth).noHighAt i ∧
      (h.expose B truth).logicalChildren B truth (LogicalIndex B truth i) := by
  have hg := Exposure.good_children _ (Proof.exposeGood B hB truth h hh.valid hh.closed)
  have hr := Proof.headReady B truth h
  obtain ⟨q,rfl,_,_,_,_⟩ := hh
  refine ⟨Proof.collapsedHeadExcludes B truth i q,?_⟩
  have hs := Proof.collapsedChildrenShape B truth i q
  change HeadReady ((Proof.D i q).expose B truth).head at hr
  generalize he : (Proof.D i q).expose B truth=e at hg hr hs ⊢
  have make (r : Proof) (h : LogicalValid B truth r ∧ r.closed)
      (hs : RawIndex i r) : LogicalIndex B truth i r := by
    obtain ⟨r',rfl⟩ := hs
    exact ⟨r',rfl,h.1.1,h.1.2.1,h.2,h.1.2.2⟩
  cases e with
  | ax => trivial
  | rep r => exact make r hg hs
  | ordinary r p => exact fun n r h=>make r (hg n r h) (hs n r h)
  | high j a s E p =>
    exact ⟨make s hg.1 hs.1,fun r hh=>make (p r) (hg.2 r hh) (hs.2 r ((hr r).mpr hh.raw))⟩

#print axioms Proof.exposeGood
#print axioms Proof.indexExposed

end ParameterFreeReaders.Buchholz.ID
