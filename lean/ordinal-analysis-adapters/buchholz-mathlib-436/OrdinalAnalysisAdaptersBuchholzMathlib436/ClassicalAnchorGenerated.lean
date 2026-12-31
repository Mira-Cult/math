import OrdinalAnalysisAdaptersBuchholzMathlib436.ClassicalAnchorMarkerValues
set_option autoImplicit false
namespace OrdinalAnalysis.ClassicalAnchors
open Ordinal Set ClassicalPolynomial HereditaryGoodstein
open scoped Ordinal
noncomputable section

def semanticBoundary : CollapseBoundary.Collapse ALabel AO :=
  leastInput.boundary (fun _ _ _=>aLabelTrans)

theorem generatedPrefix (n : Nat) (x : AO) :
    semanticBoundary.Generated (semanticMarker n) x ↔ x.val<markerValue leastC n :=
  semanticBoundary.generatedIff (semanticMarker n) (markerEmpty n) x
theorem generatedOmega (x : AO) :
    semanticBoundary.Generated (semanticMarker 1) x ↔ x.val<(omegaPower:Ordinal.{0}) := by
  rw [generatedPrefix,markerOmegaExact]
theorem generatedEpsilon (x : AO) :
    semanticBoundary.Generated (semanticMarker 2) x ↔ x.val<(ε₀:Ordinal.{0}) := by
  rw [generatedPrefix,markerEpsilonExact]
theorem generatedGamma (x : AO) :
    semanticBoundary.Generated (semanticMarker 3) x ↔ x.val<(Γ₀:Ordinal.{0}) := by
  rw [generatedPrefix,markerGammaExact]

/-- All finite applications of the actual fourth operator, with recursive
generation required on every one of its finite support elements. -/
inductive GeneratedAll : AO→Prop where
  | intro (a : ALabel) (h : ∀ x∈a.support,GeneratedAll x) : GeneratedAll (leastC.theta a)

theorem prefixInAll (n : Nat) (x : AO) (h : semanticBoundary.Generated (semanticMarker n) x) :
    GeneratedAll x := by
  induction h with
  | intro a _ _ ih=>exact .intro a ih

def liftA4 {β : Ordinal.{0}} (hβ : β<oneType) :
    A4Label (fun x y : Set.Iio β=>x.val<y.val)→ALabel
  | .poly l=>.poly (l.map (widen hβ))
  | .sep=>.sep
  | .good t=>.good ⟨HereditaryGoodstein.map (widen hβ) t.val,Legal.map (widen hβ) (s:=fun x y : AO=>x.val<y.val) (fun _ _ h=>h) t.property⟩

theorem liftA4Support {β : Ordinal.{0}} (hβ : β<oneType)
    (l : A4Label (fun x y : Set.Iio β=>x.val<y.val)) :
    (liftA4 hβ l).support=l.support.map (widen hβ) := by
  cases l with
  | poly l=>exact ClassicalPolynomial.mapSupport _ _
  | sep=>rfl
  | good t=>exact HereditaryGoodstein.mapSupport _ _

theorem liftA4Before {β : Ordinal.{0}} (hβ : β<oneType)
    {l m : A4Label (fun x y : Set.Iio β=>x.val<y.val)} (h : l.before m) :
    (liftA4 hβ l).before (liftA4 hβ m) := by
  cases l <;> cases m <;> simp [A4Label.before] at h
  · exact mapBefore (widen hβ) (s:=fun x y : AO=>x.val<y.val) (fun _ _ h=>h) h
  · trivial
  · trivial
  · trivial
  · exact HereditaryGoodstein.Before.map (widen hβ) (s:=fun x y : AO=>x.val<y.val) (fun _ _ h=>h) h

theorem gapClosedAll {δ : AO} (gap : ¬GeneratedAll δ)
    (lower : ∀ x : AO,x.val<δ.val→GeneratedAll x) :
    ∀ a : ALabel,(∀ x∈a.support,x.val<δ.val)→(leastC.theta a).val<δ.val := by
  intro a
  induction a using aLabelWF.induction with
  | h a ih=>
    intro ha
    have hc : (leastC.theta a).val≤δ.val :=
      leastInput.leastBound a δ ha (fun b h hb=>ih b h hb)
    rcases lt_or_eq_of_le hc with h|h
    · exact h
    · exfalso
      apply gap
      have e : leastC.theta a=δ:=Subtype.ext h
      rw [←e]
      exact .intro a (fun x hx=>lower x (ha x hx))

def allGapCollapse (δ : AO) (gap : ¬GeneratedAll δ)
    (lower : ∀ x : AO,x.val<δ.val→GeneratedAll x) : A4Collapse δ.val where
  theta l:=⟨(leastC.theta (liftA4 δ.property l)).val,
    gapClosedAll gap lower _ (by
      intro x hx
      rw [liftA4Support] at hx
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
      exact y.property)⟩
  support_lt l x hx := leastC.support_lt (liftA4 δ.property l) (widen δ.property x)
    (by rw [liftA4Support];exact List.mem_map_of_mem hx)
  comparison l m h hs := by
    apply leastC.comparison (liftA4 δ.property l) (liftA4 δ.property m) (liftA4Before _ h)
    intro x hx
    rw [liftA4Support] at hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    exact hs y hy

theorem generatedAllComplete (δ : AO) : GeneratedAll δ := by
  induction δ using (InvImage.wf Subtype.val Ordinal.lt_wf).induction with
  | h δ ih=>
    by_contra gap
    have lower : ∀ x : AO,x.val<δ.val→GeneratedAll x := fun x h=>ih x h
    have h:=a4Lower (allGapCollapse δ gap lower)
    rw [←oneTypeExact] at h
    exact δ.property.not_ge h

#print axioms generatedOmega
#print axioms generatedEpsilon
#print axioms generatedGamma
#print axioms generatedAllComplete
end
end OrdinalAnalysis.ClassicalAnchors
