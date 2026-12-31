import OrdinalAnalysisAdaptersBuchholzMathlib436.ClassicalAnchorLeastPrefix
set_option autoImplicit false
namespace OrdinalAnalysis.ClassicalAnchors
open Ordinal Set ClassicalPolynomial HereditaryGoodstein
open scoped Ordinal
noncomputable section
attribute [local instance] Classical.propDecidable

def downPoint {β : Ordinal.{0}} (z : Set.Iio β) (x : AO) : Set.Iio β :=
  if h:x.val<β then ⟨x.val,h⟩ else z
theorem downPointExact {β : Ordinal.{0}} (z : Set.Iio β) (x : AO) (h : x.val<β) :
    (downPoint z x).val=x.val := by simp [downPoint,h]

theorem pushPreimage {β : Ordinal.{0}} {n : Nat} (hn : 1≤n) (hn' : n≤3)
    (H : Collapse n β) (hβ : β<oneType) {a : ALabel}
    (ha : a.before (semanticMarker n)) (hs : ∀ x∈a.support,x.val<β) :
    ∃ l : Label n (Set.Iio β), pushPoly hβ l=a := by
  obtain ⟨⟨m,hm⟩,rfl⟩:=(markerPrefix n hn hn' a).mp ha
  let f:=downPoint (H.z hn)
  refine ⟨⟨m.map f,by rw [mapStage];exact hm⟩,?_⟩
  have h : ∀ x∈m.support, widen hβ (f x)=x := by
    intro x hx
    apply Subtype.ext
    exact downPointExact _ _ (hs x hx)
  change A4Label.poly ((m.map f).map (widen hβ))=A4Label.poly m
  congr 1
  cases m <;> simp [RawLabel.map,RawLabel.support] at h ⊢
  all_goals simp_all

theorem pushPolyReflect {β : Ordinal.{0}} {n : Nat} (hβ : β<oneType)
    {l m : Label n (Set.Iio β)} (h : (pushPoly hβ l).before (pushPoly hβ m)) :
    l.val.before (fun x y=>x.val<y.val) m.val := by
  change (l.val.map (widen hβ)).before _ (m.val.map (widen hβ)) at h
  rcases h with e|e
  · exact .inl (by rwa [mapTag,mapTag] at e)
  · apply Or.inr
    rcases l with ⟨l,hl⟩
    rcases m with ⟨m,hm⟩
    cases l <;> cases m <;> simp [RawLabel.map] at e ⊢
    all_goals first
      | exact e
      | rcases e with e|⟨h,e⟩
        · exact .inl e
        · exact .inr ⟨Subtype.ext (congrArg (fun x : AO=>x.val) h),e⟩

theorem prefixLeastBound {β : Ordinal.{0}} {n : Nat} (hn : 1≤n) (hn' : n≤3)
    (H : Collapse n β) (hβ : β<oneType) :
    ∀ l : Label n (Set.Iio β), (leastC.theta (pushPoly hβ l)).val≤(H.theta l).val := by
  have aux : ∀ a : ALabel, ∀ l : Label n (Set.Iio β), a=pushPoly hβ l→
      (leastC.theta a).val≤(H.theta l).val := by
    intro a
    induction a using aLabelWF.induction with
    | h a ih=>
      intro l eq
      apply leastInput.leastBound a (widen hβ (H.theta l))
      · intro x hx
        change x∈a.support at hx
        rw [eq,pushPolySupport] at hx
        obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
        exact H.support_lt l y hy
      · intro b hba hs
        have hb : b.before (semanticMarker n) := aLabelTrans hba (by rw [eq];exact pushPolyPrefix hn hn' hβ l)
        have hsb : ∀ x∈b.support,x.val<β :=
          fun x hx=>(hs x hx).trans (H.theta l).property
        obtain ⟨m,hm⟩:=pushPreimage hn hn' H hβ hb hsb
        have hml : m.val.before (fun x y=>x.val<y.val) l.val :=
          pushPolyReflect hβ (by rw [hm,←eq];exact hba)
        have hsml : ∀ x∈m.val.support,x.val<(H.theta l).val := by
          intro x hx
          apply hs (widen hβ x)
          change widen hβ x∈b.support
          rw [←hm,pushPolySupport]
          exact List.mem_map_of_mem hx
        exact (ih b hba m hm.symm).trans_lt (H.comparison m l hml hsml)
  intro l;exact aux _ _ rfl

theorem markerUpper {β : Ordinal.{0}} {n : Nat} (hn : 1≤n) (hn' : n≤3)
    (H : Collapse n β) (hβ : β<oneType) :
    markerValue leastC n≤β := by
  apply leastInput.leastBound _ (⟨β,hβ⟩ : AO)
  · intro x hx
    change x∈(semanticMarker n).support at hx
    rw [markerEmpty] at hx;cases hx
  · intro b hb hs
    obtain ⟨l,hl⟩:=pushPreimage hn hn' H hβ hb hs
    rw [←hl]
    exact (prefixLeastBound hn hn' H hβ l).trans_lt (H.theta l).property

theorem markerOmegaExact : markerValue leastC 1=(omegaPower:Ordinal.{0}) :=
  le_antisymm (markerUpper (by decide) (by decide) a1Collapse
    ((markerOmegaLower C).trans_lt (markerValueBelow C 1))) (markerOmegaLower leastC)
theorem markerEpsilonExact : markerValue leastC 2=(ε₀:Ordinal.{0}) :=
  le_antisymm (markerUpper (by decide) (by decide) a2Collapse
    ((markerEpsilonLower C).trans_lt (markerValueBelow C 2))) (markerEpsilonLower leastC)
theorem markerGammaExact : markerValue leastC 3=(Γ₀:Ordinal.{0}) :=
  le_antisymm (markerUpper (by decide) (by decide) a3Collapse
    ((markerGammaLower C).trans_lt (markerValueBelow C 3))) (markerGammaLower leastC)
#print axioms markerOmegaExact
#print axioms markerEpsilonExact
#print axioms markerGammaExact
end
end OrdinalAnalysis.ClassicalAnchors
