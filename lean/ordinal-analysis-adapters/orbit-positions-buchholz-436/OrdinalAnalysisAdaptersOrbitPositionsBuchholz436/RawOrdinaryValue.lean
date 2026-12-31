import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.RawIndexLegal
import OrdinalAnalysisAdaptersOrbitPositionsBuchholz436.RawTagRanks
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz Generalized Ordinal
noncomputable section
variable {I : Index} {κ : Ord} [Fact (0<κ)] [Countable (Generalized.Index κ)]
variable (A : OrdinalTags I κ)

theorem labelBottom (C : CoherentTags I) : label A I.bottom=zeroTag κ := by
  by_contra h
  have l : zeroTag κ<label A I.bottom := lt_of_le_of_ne (zeroTag_le _) (Ne.symm h)
  let i := A.equiv.symm (zeroTag κ)
  have he : label A i.val=zeroTag κ := by simp [i,label,A.equiv.apply_symm_apply,(A.equiv.symm (zeroTag κ)).property]
  have g := (label_before A i.property C.bottomValid).mpr (he.symm ▸ l)
  rcases C.min i.val i.property with eq|lt
  · have e := congrArg (label A) eq
    rw [he] at e
    exact h e.symm
  · exact lt_asymm l (he ▸ (label_before A C.bottomValid i.property).mp lt)

/-- The raw countability test examines the first principal. The
actual sorted legality condition forces every following principal to
have bottom label as well. -/
theorem countableOuter_head (t : Indexed.Term (Generalized.Index κ)) (h : Indexed.Legal t) :
    countableOuter t ↔ (match t with | .zero => True | .cons i _ _ => i=zeroTag κ) := by
  induction t with
  | zero=>rfl
  | cons i a t ia it =>
    constructor
    · exact fun q=>q.1
    · intro q
      refine ⟨q,(it h.2.1).mpr ?_⟩
      cases t with
      | zero=>trivial
      | cons j b u=>
        rcases h.2.2.2 with lt|⟨eq,_⟩
        · exact False.elim ((zeroTag_le j).not_gt (q ▸ lt))
        · exact eq.trans q

theorem raw_countable_exact (C : CoherentTags I) (t : RawTerm)
    (h : rawLegal I t=true) :
    countable I t=true ↔ countableOuter (ordinalTerm A t) := by
  have hl:=rawLegalLabels t h
  rw [countableOuter_head _ ((ordinal_legal A t hl).mp h)]
  cases t with
  | zero=>simp [countable,ordinalTerm]
  | cons i a t=>
    simp only [countable,decide_eq_true_eq,ordinalTerm]
    rw [←labelBottom A C,label_eq A hl.1 C.bottomValid]

abbrev RawCountable (I : Index) :=
  {a : RawTerm // rawLegal I a=true ∧ countable I a=true}

noncomputable def rawCountableIso (C : CoherentTags I) :
    RawCountable I ≃ Generalized.CountableTerm κ where
  toFun a := ⟨ordinalTerm A a.val,
    (ordinal_legal A a.val (rawLegalLabels _ a.property.1)).mp a.property.1,
    (raw_countable_exact A C a.val a.property.1).mp a.property.2⟩
  invFun a := by
    have h := numericLabels A a.val
    have hl : rawLegal I (numericTerm A a.val)=true :=
      (ordinal_legal A _ h).mpr (ordinal_numeric A _ ▸ a.property.1)
    exact ⟨numericTerm A a.val,hl,(raw_countable_exact A C _ hl).mpr (ordinal_numeric A _ ▸ a.property.2)⟩
  left_inv a := Subtype.ext (numeric_ordinal A _ (rawLegalLabels _ a.property.1))
  right_inv a := Subtype.ext (ordinal_numeric A _)

theorem rawCountable_before (C : CoherentTags I) (a b : RawCountable I) :
    rawBefore I a.val b.val=true ↔ Indexed.LT (rawCountableIso A C a).val (rawCountableIso A C b).val :=
  ordinal_before A _ _ (rawLegalLabels _ a.property.1) (rawLegalLabels _ b.property.1)

noncomputable def rawOrdinalIso (C : CoherentTags I) :
    RawCountable I ≃ {a : Ord // a<Generalized.benchmark κ} :=
  (rawCountableIso A C).trans countableIso

theorem rawOrdinal_before (C : CoherentTags I) (a b : RawCountable I) :
    rawBefore I a.val b.val=true ↔ (rawOrdinalIso A C a).val<(rawOrdinalIso A C b).val :=
  (rawCountable_before A C a b).trans (countableIso_exact _ _)

#print axioms rawOrdinalIso
#print axioms rawOrdinal_before
end
end NativeLongAsk.OrderSemantic.OrbitPosition
