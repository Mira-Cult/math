import NativeFTypeSubMeaning
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

/-- Rank-zero functional fragment, with the exact native term constructors.
The type-level lambda/application rules are absent at this grade. -/
inductive FTyped : List FType → NativeLongAsk.Term → FType → Prop where
  | var {Γ i a} : Γ[i]? = some a → FTyped Γ (.var i) a
  | lam {Γ a b m} : FTyped (a::Γ) m b → FTyped Γ (.lam a.ty m) (.arr a b)
  | app {Γ f x a b} : FTyped Γ f (.arr a b) → FTyped Γ x a → FTyped Γ (.app f x) b
  | gen {Γ b m} : FTyped (Γ.map (fun a => a.ren (·+1))) m b → FTyped Γ (.gen .star m) (.all b)
  | spec {Γ f b a} : FTyped Γ f (.all b) → FTyped Γ (.spec f a.ty) (b.plug a)
  | ask {Γ f a} : FTyped Γ f (.arr fCN a) → FTyped Γ (.ask f) a

def RelatedEnv (Γ : List FType) (η : Nat → Nat) (σ : Nat → Q B) :=
  ∀ i a, Γ[i]? = some a → Meaning B η a (σ i)

theorem relatedEnvExtend (Γ : List FType) (η : Nat → Nat) (σ : Nat → Q B)
    (h : RelatedEnv Γ η σ) (a : FType) (v : Q B) (hv : Meaning B η a v) :
    RelatedEnv (a::Γ) η (extendEnv v σ) := by
  intro i b hi
  cases i with
  | zero =>
    simp at hi
    subst b; exact hv
  | succ i => exact h i b hi

theorem relatedEnvTypeExtend (Γ : List FType) (η : Nat → Nat) (σ : Nat → Q B)
    (h : RelatedEnv Γ η σ) (A : Nat) :
    RelatedEnv (Γ.map (fun a => a.ren (·+1))) (setExtend A η) σ := by
  intro i b hi
  rw [List.getElem?_map] at hi
  cases e : Γ[i]? with
  | none => simp [e] at hi
  | some a =>
    simp [e] at hi
    subst b
    exact (meaningRen a (setExtend A η) (·+1) (σ i)).mpr (h i a e)

theorem typeEnvCandidateExtend (η : Nat → Nat) (hη : ∀ i, ClosedCandidate (B:=B) (η i))
    (A : Nat) (hA : ClosedCandidate (B:=B) A) : ∀ i, ClosedCandidate (B:=B) (setExtend A η i) := by
  intro i; cases i with
  | zero => exact hA
  | succ i => exact hη i

/-- Actual logical-relations proof for every fixed rank-zero derivation
and all internal environments, including arbitrary internal replies.
All relatedness induction is witnessed in the original source model. -/
theorem fundamentalF {Γ t a} (ht : FTyped Γ t a) :
    ∀ (ρ σ : Nat → Q B) (η : Nat → Nat),
      TyEnv ρ → TmEnv σ → (∀ i, ClosedCandidate (B:=B) (η i)) →
      RelatedEnv Γ η σ → ∀ D, MeaningEq B η a D → CComp D (tmInst ρ σ 0 0 t) := by
  induction ht with
  | var hi =>
    rename_i Γ i a
    intro ρ σ η hρ hσ hη hrel D hD
    change CComp D (σ i)
    exact relCompValue (canonicalCompRelation B) D _ (hσ i).1 ((hD _).mpr (hrel i a hi))
  | lam ht ih =>
    rename_i Γ a b m
    intro ρ σ η hρ hσ hη hrel E hE
    obtain ⟨C,hC⟩ := meaningExists (B:=B) η a
    obtain ⟨D,hD⟩ := meaningExists (B:=B) η b
    have hED := meaningArr η a b C D E hC hD hE
    have hc := tmInstCanon ρ σ hρ hσ (.lam a.ty m) 0 0
    have hcl := tmInstClosed ρ σ hρ hσ (.lam a.ty m) 0 0
    change CComp E (ctor2 (tyInst ρ 0 a.ty) (tmInst ρ σ 1 0 m) 1)
    apply closedCompLam C D E hED _ hc (ctor2Tag _ _ _) hcl
    intro v u hv hm hu hs
    change SubTask v (l (r (ctor2 (tyInst ρ 0 a.ty) (tmInst ρ σ 1 0 m) 1))) u at hs
    rw [ctor2Right] at hs
    have hv' := meaningCandidateClosed η hη a C hC v hm
    rw [tmInstSub ρ σ hσ v hv'.2 m 0 0 u hu hs]
    exact ih ρ (extendEnv v σ) η hρ (tmEnvExtend σ hσ v hv') hη
      (relatedEnvExtend Γ η σ hrel a v ((hC v).mp hm)) D hD
  | app h1 h2 ih1 ih2 =>
    rename_i Γ f x a b
    intro ρ σ η hρ hσ hη hrel D hD
    obtain ⟨C,hC⟩ := meaningExists (B:=B) η a
    obtain ⟨E,hE⟩ := meaningExists (B:=B) η (.arr a b)
    have hf := ih1 ρ σ η hρ hσ hη hrel E hE
    have hx := ih2 ρ σ η hρ hσ hη hrel C hC
    exact closedCompApp C D E (meaningArr η a b C D E hC hD hE) _ _ hf hx _
      (tmInstCanon ρ σ hρ hσ (.app f x) 0 0) (appShape _ _)
  | gen ht ih =>
    rename_i Γ b m
    intro ρ σ η hρ hσ hη hrel E hE
    have hE' := (meaningAll η b E).mp hE
    have hc := tmInstCanon ρ σ hρ hσ (.gen .star m) 0 0
    have hcl := tmInstClosed ρ σ hρ hσ (.gen .star m) 0 0
    change CComp E (ctor2 Aperture.PRA.Z (tmInst ρ σ 0 1 m) 3)
    apply closedPolyGen (meaningFamily B η b) B.enough E hE' _ hc (ctor2Tag _ _ _) hcl
    intro s hs A D hF u hu hsub
    obtain ⟨hsc,hA,hD⟩ := hF
    change TmTySubN s (l (r (ctor2 Aperture.PRA.Z (tmInst ρ σ 0 1 m) 3))) u Aperture.PRA.Z at hsub
    rw [ctor2Right] at hsub
    rw [tmInstTySub ρ σ hρ hσ s hsc m 0 0 u hu hsub]
    exact ih (extendEnv s ρ) σ (setExtend A η) (tyEnvExtend ρ hρ s ⟨hs,hsc⟩) hσ
      (typeEnvCandidateExtend η hη A hA) (relatedEnvTypeExtend Γ η σ hrel A) D hD
  | spec ht ih =>
    rename_i Γ f b a
    intro ρ σ η hρ hσ hη hrel D hD
    obtain ⟨A,hA⟩ := meaningExists (B:=B) η a
    obtain ⟨E,hE⟩ := meaningExists (B:=B) η (.all b)
    have hD' : MeaningEq B (setExtend A η) b D := fun v => (hD v).trans (meaningPlug b a η A hA v)
    have hs := tyInstCanon ρ hρ a.ty 0
    have hsc := tyInstClosed ρ hρ a.ty 0
    have hF : (meaningFamily B η b).rel (tyInst ρ 0 a.ty) A D :=
      ⟨hsc,meaningCandidateClosed η hη a A hA,hD'⟩
    exact closedPolySpec (meaningFamily B η b) E D ((meaningAll η b E).mp hE) _ _ hs A hF
      (ih ρ σ η hρ hσ hη hrel E hE) _ (tmInstCanon ρ σ hρ hσ (.spec f a.ty) 0 0) (specShape _ _)
  | ask ht ih =>
    rename_i Γ f a
    intro ρ σ η hρ hσ hη hrel D hD
    obtain ⟨C,hC⟩ := meaningExists (B:=B) η fCN
    obtain ⟨E,hE⟩ := meaningExists (B:=B) η (.arr fCN a)
    exact churchAsk C D E (meaningCN η C hC) (meaningArr η fCN a C D E hC hD hE) _
      (ih ρ σ η hρ hσ hη hrel E hE) _ (tmInstCanon ρ σ hρ hσ (.ask f) 0 0) (askShape _)

#print axioms fundamentalF
end
end NativeLongAsk.FinitePlan.Numeric
