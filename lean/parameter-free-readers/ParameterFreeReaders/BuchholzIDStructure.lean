import ParameterFreeReaders.BuchholzIDHead

namespace ParameterFreeReaders.Buchholz.ID

open ParameterFreeReaders.Buchholz

def Exposure.cutChildren : Exposure → Prop
  | .ordinary (.cut _) premise => ∃ x y,premise 0=some x ∧ premise 1=some y
  | _ => True

def Exposure.degree (e : Exposure) : Nat :=
  if e.complex then e.cutFormula.rank+1 else 0

def Exposure.children (P : Proof → Prop) : Exposure → Prop
  | .ax _ => True
  | .rep q => P q
  | .ordinary _ p => ∀ n q,p n=some q → P q
  | .high _ _ s eligible p => P s ∧ ∀ q,eligible q → P (p q)

def Exposure.noHighAt (σ : Nat) : Exposure → Prop
  | .high μ .. => μ<σ
  | _ => True

theorem Exposure.mapCutChildren (e : Exposure) (f : Proof → Proof)
    (h : e.cutChildren) : (e.mapTerms f).cutChildren := by
  cases e with
  | ordinary r p =>
    cases r <;> try trivial
    obtain ⟨x,y,hx,hy⟩ := h
    exact ⟨f x,f y,by simp [hx],by simp [hy]⟩
  | ax | rep | high => trivial

theorem Exposure.mapDegree (e : Exposure) (f : Proof → Proof) :
    (e.mapTerms f).degree=e.degree := by
  cases e <;> rfl

theorem Exposure.collapseNoHigh (e : Exposure) (σ : Nat) :
    (e.collapse σ).noHighAt σ := by
  cases e with
  | high μ atom s elig p =>
    by_cases h : μ<σ <;> simp [collapse,noHighAt,h]
  | ax | rep | ordinary => trivial

theorem Exposure.collapseChildrenD (e : Exposure) (σ : Nat) :
    (e.collapse σ).children (fun h=>∃ q,h=.D σ q) := by
  cases e with
  | ax => trivial
  | rep q => exact ⟨q,rfl⟩
  | ordinary r p =>
    intro n q h
    cases hp : p n with
    | none => simp [hp] at h
    | some r => exact ⟨r,by simpa [collapse,mapTerms,children,hp] using h.symm⟩
  | high μ atom s elig p =>
    by_cases h : μ<σ
    · simp only [collapse,h,↓reduceIte,children]
      exact ⟨⟨s,rfl⟩,fun q _=>⟨p q,rfl⟩⟩
    · simp only [collapse,h,↓reduceIte,children]
      exact ⟨p (.D μ s),rfl⟩

theorem Exposure.collapseDegreeLE (e : Exposure) (σ : Nat) :
    (e.collapse σ).degree≤e.degree := by
  cases e with
  | high μ atom s elig p => by_cases h : μ<σ <;> simp [collapse,degree,complex,h]
  | ax | rep | ordinary => exact Nat.le_refl _

theorem Exposure.collapseCutChildren (e : Exposure) (σ : Nat) (h : e.cutChildren) :
    (e.collapse σ).cutChildren := by
  cases e with
  | high μ atom s elig p => by_cases h : μ<σ <;> simp [collapse,cutChildren,h]
  | ordinary r p => exact mapCutChildren _ _ h
  | ax | rep => trivial

theorem Exposure.invertCutChildren (e : Exposure) (C : Formula) (n : Nat) (h : e.cutChildren) :
    (e.invert C n).cutChildren := by
  cases e with
  | ordinary r p =>
    cases hi : (r.Jchoose C n).bind p with
    | some q => simp [invert,hi,cutChildren]
    | none => simpa [invert,hi] using mapCutChildren (Exposure.ordinary r p) (Proof.J C n) h
  | ax | rep | high => trivial

theorem Exposure.invertDegreeLE (e : Exposure) (C : Formula) (n : Nat) :
    (e.invert C n).degree≤e.degree := by
  cases e with
  | ordinary r p =>
    cases hi : (r.Jchoose C n).bind p with
    | some q => simp [invert,hi,degree,complex]
    | none =>
      rw [invert,hi,mapDegree]; exact Nat.le_refl _
  | ax | rep | high => exact Nat.le_refl _

theorem Exposure.reduceCutChildren (e : Exposure) (C : Formula) (x : Proof) (h : e.cutChildren) :
    (e.reduce C x).cutChildren := by
  cases e with
  | ax Γ => cases hp : (Exposure.ax Γ).principalAx C <;> simp [reduce,hp,cutChildren]
  | rep | high => trivial
  | ordinary r p =>
    cases hi : ((Exposure.ordinary r p).Rchoose C).bind p with
    | none => simpa [reduce,hi] using mapCutChildren (Exposure.ordinary r p) (Proof.R C x) h
    | some q =>
      simp only [reduce,hi,cutChildren]
      cases (C.conjunct ((Exposure.ordinary r p).Rinvert C)).swapCut <;> exact ⟨_,_,rfl,rfl⟩

theorem Exposure.degreeReduceCutChildren (e : Exposure) (h : e.cutChildren) :
    e.degreeReduce.cutChildren := by
  cases e with
  | ax | rep | high => trivial
  | ordinary r p =>
    by_cases hc : r.complex
    · simp only [degreeReduce,Exposure.complex,hc,↓reduceIte]
      cases h₀ : p 0 <;> cases h₁ : p 1
      · exact mapCutChildren _ _ h
      · exact mapCutChildren _ _ h
      · exact mapCutChildren _ _ h
      · trivial
    · simp only [degreeReduce,Exposure.complex,hc]
      exact mapCutChildren _ _ h

theorem Exposure.substituteCutChildren (B : Bank) (c : ReplaceContext)
    (e : Exposure) (h : e.cutChildren) : (e.substitute B c).cutChildren := by
  cases e with
  | ax | rep | high => trivial
  | ordinary r p =>
    cases r with
    | conj A C =>
      by_cases hr : (OrdinaryRule.conj A C).selected c <;>
        simp [substitute,OrdinaryRule.principalClosure,OrdinaryRule.replace,hr,cutChildren]
    | disj A C right =>
      by_cases hr : (OrdinaryRule.disj A C right).selected c <;>
        simp [substitute,OrdinaryRule.principalClosure,OrdinaryRule.replace,hr,cutChildren]
    | all A =>
      by_cases hr : (OrdinaryRule.all A).selected c <;>
        simp [substitute,OrdinaryRule.principalClosure,OrdinaryRule.replace,hr,cutChildren]
    | ex A t =>
      by_cases hr : (OrdinaryRule.ex A t).selected c <;>
        simp [substitute,OrdinaryRule.principalClosure,OrdinaryRule.replace,hr,cutChildren]
    | closure i t =>
      cases hr : (OrdinaryRule.closure i t).principalClosure c <;> cases hp : p 0 <;>
        simp [substitute,hr,hp,cutChildren,OrdinaryRule.replace]
    | cut C =>
      obtain ⟨x,y,hx,hy⟩ := h
      exact ⟨((OrdinaryRule.cut C).childContext B c 0).wrap x,((OrdinaryRule.cut C).childContext B c 1).wrap y,by simp [hx],by simp [hy]⟩

theorem Proof.exposeCutChildren (B : Bank) (truth : Nat → List Nat → Bool) (h : Proof) :
    (h.expose B truth).cutChildren := by
  induction h with
  | R C x y ix iy =>
    cases hc : C.isArithmetic
    · simpa [Proof.expose,hc] using Exposure.reduceCutChildren _ C x iy
    · simp only [Proof.expose,hc,Exposure.cutChildren]
      exact ⟨x,y,rfl,rfl⟩
  | J C n h ih => exact Exposure.invertCutChildren _ C n ih
  | E h ih => exact Exposure.degreeReduceCutChildren _ ih
  | S i F Pi h ih => exact Exposure.substituteCutChildren B ⟨i,F,Pi⟩ _ ih
  | D σ h ih => exact Exposure.collapseCutChildren _ σ ih
  | _ => trivial

theorem Proof.collapsedHeadExcludes (B : Bank) (truth : Nat → List Nat → Bool)
    (σ : Nat) (h : Proof) : ((Proof.D σ h).expose B truth).noHighAt σ :=
  Exposure.collapseNoHigh _ _

theorem Proof.collapsedChildrenShape (B : Bank) (truth : Nat → List Nat → Bool)
    (σ : Nat) (h : Proof) :
    ((Proof.D σ h).expose B truth).children (fun q=>∃ r,q=.D σ r) :=
  Exposure.collapseChildrenD _ _

theorem Exposure.degreeReduceZero (e : Exposure) (h : e.cutChildren) :
    e.degreeReduce.degree=0 := by
  by_cases hc : e.complex
  · cases e with
    | ax | rep | high => cases hc
    | ordinary r p =>
      have hr : r.complex=true := hc
      cases r with
      | cut C =>
        obtain ⟨x,y,hx,hy⟩ := h
        simp [degreeReduce,complex,hr,hx,hy,degree]
      | _ => cases hr
  · have he : e.degreeReduce=e.mapTerms Proof.E := by simp [degreeReduce,hc]
    rw [he,mapDegree]
    simp [degree,hc]

theorem Exposure.substituteDegreeLE (B : Bank) (c : ReplaceContext) (e : Exposure) :
    (e.substitute B c).degree≤e.degree := by
  cases e with
  | ax | rep | high => exact Nat.le_refl _
  | ordinary r p =>
    cases r with
    | conj A C =>
      by_cases hr : (OrdinaryRule.conj A C).selected c <;>
        simp [substitute,OrdinaryRule.principalClosure,OrdinaryRule.replace,hr,degree,complex,OrdinaryRule.complex]
    | disj A C right =>
      by_cases hr : (OrdinaryRule.disj A C right).selected c <;>
        simp [substitute,OrdinaryRule.principalClosure,OrdinaryRule.replace,hr,degree,complex,OrdinaryRule.complex]
    | all A =>
      by_cases hr : (OrdinaryRule.all A).selected c <;>
        simp [substitute,OrdinaryRule.principalClosure,OrdinaryRule.replace,hr,degree,complex,OrdinaryRule.complex]
    | ex A t =>
      by_cases hr : (OrdinaryRule.ex A t).selected c <;>
        simp [substitute,OrdinaryRule.principalClosure,OrdinaryRule.replace,hr,degree,complex,OrdinaryRule.complex]
    | closure i t =>
      cases hr : (OrdinaryRule.closure i t).principalClosure c <;> cases hp : p 0 <;>
        simp [substitute,hr,hp,degree,complex,OrdinaryRule.complex,OrdinaryRule.replace]
    | cut C => exact Nat.le_refl _

theorem Formula.conjunctRankLT (C : Formula) (n : Nat) (h : C.isConjunctive) :
    (C.conjunct n).rank<C.rank := by
  cases C with
  | conj A B =>
    simp only [Formula.conjunct,Formula.rank]
    split
    · exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
    · exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
  | all A =>
    simp [Formula.conjunct,Formula.at,Formula.rank_subst,Formula.rank]
  | _ => cases h

theorem Exposure.selectedCutConjunctive (e : Exposure) (C : Formula) (n : Nat)
    (h : e.Rchoose C=some n) : C.isConjunctive := by
  cases e with
  | ax | rep | high => cases h
  | ordinary r p =>
    cases r with
    | disj A B right =>
      simp only [Exposure.Rchoose] at h
      split at h
      · rename_i hc
        cases C <;> simp [Formula.neg] at hc
        trivial
      · cases h
    | ex A t =>
      simp only [Exposure.Rchoose] at h
      split at h
      · rename_i hc
        cases C <;> simp [Formula.neg] at hc
        trivial
      · cases h
    | _ => cases h

theorem Exposure.reduceDegreeLE (e : Exposure) (C : Formula) (x : Proof) :
    (e.reduce C x).degree≤max C.rank e.degree := by
  cases e with
  | ax Γ =>
    cases hp : (Exposure.ax Γ).principalAx C <;> simp [reduce,hp,degree,complex]
  | rep | high => exact Nat.zero_le _
  | ordinary r p =>
    cases hp : ((Exposure.ordinary r p).Rchoose C).bind p with
    | none =>
      rw [reduce,hp,mapDegree]
      exact Nat.le_max_right _ _
    | some q =>
      cases hs : (Exposure.ordinary r p).Rchoose C with
      | none => simp [hs] at hp
      | some n =>
        have hl := Formula.conjunctRankLT C ((Exposure.ordinary r p).Rinvert C)
          (Exposure.selectedCutConjunctive _ _ _ hs)
        simp only [reduce,hp,degree,complex,cutFormula]
        split
        · exact Nat.le_trans (by rw [Formula.orientCutRank]; omega : (C.conjunct ((Exposure.ordinary r p).Rinvert C)).orientCut.rank+1≤C.rank)
            (Nat.le_max_left _ _)
        · exact Nat.zero_le _

/-- Exposed cut degree is bounded by the actual finite stored degree.
This does not require the full validity predicate, since it follows
solely from the exact finite head equations. -/
theorem Proof.exposeDegreeLE (B : Bank) (truth : Nat → List Nat → Bool) (h : Proof) :
    (h.expose B truth).degree≤h.degree := by
  induction h with
  | R C x y ix iy =>
    cases hc : C.isArithmetic
    · simp only [Proof.expose,hc,Proof.degree,Bool.false_eq_true,↓reduceIte]
      have hh := Exposure.reduceDegreeLE (y.expose B truth) C x
      omega
    · cases C <;> try cases hc
      exact Nat.zero_le _
  | J C n h ih => exact Nat.le_trans (Exposure.invertDegreeLE _ C n) ih
  | E h ih =>
    rw [Proof.expose,Exposure.degreeReduceZero _ (Proof.exposeCutChildren B truth h)]
    exact Nat.zero_le _
  | S i F Pi h ih => exact Nat.le_trans (Exposure.substituteDegreeLE B ⟨i,F,Pi⟩ _) ih
  | D σ h ih => exact Nat.le_trans (Exposure.collapseDegreeLE _ σ) ih
  | _ => exact Nat.zero_le _

#print axioms Proof.exposeDegreeLE
#print axioms Proof.exposeCutChildren
#print axioms Proof.collapsedHeadExcludes
#print axioms Proof.collapsedChildrenShape

end ParameterFreeReaders.Buchholz.ID
