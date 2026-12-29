import NativeHMeaningClauses
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

/-- The grade-indexed native typing syntax. Kinds are the finite tower;
conversion is ordinary typed beta congruence. All admission checks are
numerical syntactic requirements, not hypotheses about a source model. -/
inductive HTyped (grade : Nat) : (Nat → Nat) → List HType → NativeLongAsk.Term → HType → Prop where
  | var {ctx Γ i a} : Γ[i]? = some a → a.level=0 → HWellAt grade ctx a → HTyped grade ctx Γ (.var i) a
  | lam {ctx Γ a b m} : a.level=0 → HWellAt grade ctx a →
      HTyped grade ctx (a::Γ) m b → HTyped grade ctx Γ (.lam a.ty m) (.arr a b)
  | app {ctx Γ f x a b} : HTyped grade ctx Γ f (.arr a b) → HTyped grade ctx Γ x a →
      HTyped grade ctx Γ (.app f x) b
  | gen {ctx Γ n b m} : (kindSort n).level < grade →
      HTyped grade (setExtend n ctx) (Γ.map (fun a => a.ren (·+1))) m b →
      HTyped grade ctx Γ (.gen (levelKind n) m) (.all n b)
  | spec {ctx Γ n f b a} : HTyped grade ctx Γ f (.all n b) →
      a.level=n → HWellAt grade ctx a → HTyped grade ctx Γ (.spec f a.ty) (b.plug ctx a)
  | ask {ctx Γ f a} : HTyped grade ctx Γ f (.arr hCN a) → HTyped grade ctx Γ (.ask f) a
  | conv {ctx Γ m a b} : HTyped grade ctx Γ m a → HConv grade ctx a b →
      b.level=0 → HWellAt grade ctx b → HTyped grade ctx Γ m b

theorem hTypedWell {ctx Γ t a} (ht : HTyped B.level ctx Γ t a) (hc : ∀ i, Admitted B (ctx i)) :
    a.level=0 ∧ HWell B ctx a := by
  induction ht with
  | var hi ea ha => exact ⟨ea,ha⟩
  | lam ea hwa ht ih =>
    have h := ih hc
    exact ⟨rfl,ea,h.1,hwa,h.2⟩
  | app hf hx ihf ihx => exact ⟨(ihf hc).2.2.1,(ihf hc).2.2.2.2⟩
  | gen hn ht ih =>
    have h := ih (admittedCtxExtend _ hc _ hn)
    exact ⟨rfl,hn,h.1,h.2⟩
  | spec hf ea ha ih =>
    rename_i ctx Γ n f b a
    have hb := (ih hc).2
    have h := hWellPlug ctx n a b ha ea hb.2.2 hc
    exact ⟨h.1.trans hb.2.1,h.2⟩
  | ask hf ih => exact ⟨(ih hc).2.2.1,(ih hc).2.2.2.2⟩
  | conv ht hconv eb hb ih => exact ⟨eb,hb⟩

def HRelatedEnv (Γ : List HType) (η : Nat → Nat) (σ : Nat → Q B) :=
  ∀ i a, Γ[i]? = some a → ∀ C, HMeaning B η a C → setMem B C (σ i)

theorem hRelatedExtend (ctx : Nat → Nat) (Γ : List HType) (η : Nat → Nat) (σ : Nat → Q B)
    (hη : HEnv B ctx η) (h : HRelatedEnv Γ η σ) (a : HType)
    (ha : HWell B ctx a) (ea : a.level=0) (v : Q B) (A : Nat) (hA : HMeaning B η a A)
    (hv : setMem B A v) : HRelatedEnv (a::Γ) η (extendEnv v σ) := by
  intro i b hi C hC
  cases i with
  | zero =>
    simp at hi
    subst b
    exact (starMemReplace A C (ea ▸ hMeaningUnique ctx η a ha hη A C hA hC) v).mp hv
  | succ i => exact h i b hi C hC

theorem hRelatedTypeExtend (Γ : List HType) (η : Nat → Nat) (σ : Nat → Q B)
    (h : HRelatedEnv Γ η σ) (A : Nat) :
    HRelatedEnv (Γ.map (fun a => a.ren (·+1))) (setExtend A η) σ := by
  intro i b hi C hC
  rw [List.getElem?_map] at hi
  cases e : Γ[i]? with
  | none => simp [e] at hi
  | some a =>
    simp [e] at hi
    subst b
    exact h i a e C ((hMeaningRen a (setExtend A η) (·+1) C).mp hC)

/-- Every fixed finite-grade typed derivation has an internal candidate
interpretation in the original source theory. All set comprehension
used above is at sort ≤ grade+1, all reduction rules are the actual
canonical native checker, and query arguments have already been
proved related for arbitrary nonstandard internal numerals. -/
theorem hFundamental {ctx Γ t a} (ht : HTyped B.level ctx Γ t a) :
    (∀ i, Admitted B (ctx i)) → ∀ (ρ σ : Nat → Q B) (η : Nat → Nat),
      TyEnv ρ → TmEnv σ → HEnv B ctx η → HRelatedEnv Γ η σ →
      ∀ D, HMeaning B η a D → CComp D (tmInst ρ σ 0 0 t) := by
  induction ht with
  | var hi ea ha =>
    rename_i ctx Γ i a
    intro hc ρ σ η hρ hσ hη hrel D hD
    change CComp D (σ i)
    exact relCompValue (canonicalCompRelation B) D _ (hσ i).1 (hrel i a hi _ hD)
  | lam ea ha ht ih =>
    rename_i ctx Γ a b m
    intro hctx ρ σ η hρ hσ hη hrel E hE
    have hwb := hTypedWell ht hctx
    obtain ⟨C,hC,eC⟩ := hMeaningExists ctx η a ha hη
    obtain ⟨D,hD,eD⟩ := hMeaningExists ctx η b hwb.2 hη
    have hED := (hMeaningArr ctx η a b ha hwb.2 ea hwb.1 hη C D E eC eD).mp hE
    have hc := tmInstCanon ρ σ hρ hσ (.lam a.ty m) 0 0
    have hcl := tmInstClosed ρ σ hρ hσ (.lam a.ty m) 0 0
    change CComp E (ctor2 (tyInst ρ 0 a.ty) (tmInst ρ σ 1 0 m) 1)
    apply closedCompLam C D E hED _ hc (ctor2Tag _ _ _) hcl
    intro v u hv hm hu hs
    change SubTask v (l (r (ctor2 (tyInst ρ 0 a.ty) (tmInst ρ σ 1 0 m) 1))) u at hs
    rw [ctor2Right] at hs
    have hcv : kindValid B 0 C := ea ▸ hC
    have hv' := hcv v hm
    rw [tmInstSub ρ σ hσ v hv'.2 m 0 0 u hu hs]
    exact ih hctx ρ (extendEnv v σ) η hρ (tmEnvExtend σ hσ v hv') hη
      (hRelatedExtend ctx Γ η σ hη hrel a ha ea v C eC hm) D eD
  | app h1 h2 ih1 ih2 =>
    rename_i ctx Γ f x a b
    intro hctx ρ σ η hρ hσ hη hrel D hD
    have ⟨ea,eb,ha,hb⟩ := (hTypedWell h1 hctx).2
    obtain ⟨C,_,hC⟩ := hMeaningExists ctx η a ha hη
    obtain ⟨E,_,hE⟩ := hMeaningExists ctx η (.arr a b) ⟨ea,eb,ha,hb⟩ hη
    have hf := ih1 hctx ρ σ η hρ hσ hη hrel E hE
    have hx := ih2 hctx ρ σ η hρ hσ hη hrel C hC
    exact closedCompApp C D E ((hMeaningArr ctx η a b ha hb ea eb hη C D E hC hD).mp hE) _ _ hf hx _
      (tmInstCanon ρ σ hρ hσ (.app f x) 0 0) (appShape _ _)
  | gen hn ht ih =>
    rename_i ctx Γ n b m
    intro hctx ρ σ η hρ hσ hη hrel E hE
    have hctx' := admittedCtxExtend ctx hctx n hn
    have ⟨eb,hb⟩ := hTypedWell ht hctx'
    let F := hPolyFamily B ctx η n b hn eb hb
    have hE' := (hMeaningAll ctx η n b hn eb hb E).mp hE
    have hc := tmInstCanon ρ σ hρ hσ (.gen (levelKind n) m) 0 0
    have hcl := tmInstClosed ρ σ hρ hσ (.gen (levelKind n) m) 0 0
    change CComp E (ctor2 (kindInst (levelKind n)) (tmInst ρ σ 0 1 m) 3)
    apply closedPolyGen F hn E hE' _ hc (ctor2Tag _ _ _) hcl
    intro s hs A D hF u hu hsub
    obtain ⟨hsc,hA,hD⟩ := hF
    change TmTySubN s (l (r (ctor2 (kindInst (levelKind n)) (tmInst ρ σ 0 1 m) 3))) u Aperture.PRA.Z at hsub
    rw [ctor2Right] at hsub
    rw [tmInstTySub ρ σ hρ hσ s hsc m 0 0 u hu hsub]
    exact ih hctx' (extendEnv s ρ) σ (setExtend A η) (tyEnvExtend ρ hρ s ⟨hs,hsc⟩) hσ
      (hEnvExtend ctx η hη n A hA) (hRelatedTypeExtend Γ η σ hrel A) D hD
  | spec ht ea ha ih =>
    rename_i ctx Γ n f b a
    intro hctx ρ σ η hρ hσ hη hrel D hD
    have ⟨hn,eb,hb⟩ := (hTypedWell ht hctx).2
    obtain ⟨A,hAv,hA⟩ := hMeaningExists ctx η a ha hη
    obtain ⟨E,_,hE⟩ := hMeaningExists ctx η (.all n b) ⟨hn,eb,hb⟩ hη
    have hD' := (hMeaningPlug ctx η n b a hb ha ea hη A hA D).mp hD
    have hs := tyInstCanon ρ hρ a.ty 0
    have hsc := tyInstClosed ρ hρ a.ty 0
    let F := hPolyFamily B ctx η n b hn eb hb
    have hF : F.rel (tyInst ρ 0 a.ty) A D := ⟨hsc,ea ▸ hAv,hD'⟩
    exact closedPolySpec F E D ((hMeaningAll ctx η n b hn eb hb E).mp hE) _ _ hs A hF
      (ih hctx ρ σ η hρ hσ hη hrel E hE) _ (tmInstCanon ρ σ hρ hσ (.spec f a.ty) 0 0) (specShape _ _)
  | ask ht ih =>
    rename_i ctx Γ f a
    intro hctx ρ σ η hρ hσ hη hrel D hD
    have ⟨ec,ea,hc,ha⟩ := (hTypedWell ht hctx).2
    obtain ⟨C,_,hC⟩ := hMeaningExists ctx η hCN hc hη
    obtain ⟨E,_,hE⟩ := hMeaningExists ctx η (.arr hCN a) ⟨ec,ea,hc,ha⟩ hη
    exact churchAsk C D E (hCNMeaning ctx η hη C hC)
      ((hMeaningArr ctx η hCN a hc ha ec ea hη C D E hC hD).mp hE) _
      (ih hctx ρ σ η hρ hσ hη hrel E hE) _ (tmInstCanon ρ σ hρ hσ (.ask f) 0 0) (askShape _)
  | conv ht hconv eb hb ih =>
    rename_i ctx Γ m a b
    intro hctx ρ σ η hρ hσ hη hrel D hD
    have ha := (hTypedWell ht hctx).2
    exact ih hctx ρ σ η hρ hσ hη hrel D ((hConversionSound hconv ha hb hctx η hη D).mpr hD)

#print axioms hTypedWell
#print axioms hFundamental
end
end NativeLongAsk.FinitePlan.Numeric
