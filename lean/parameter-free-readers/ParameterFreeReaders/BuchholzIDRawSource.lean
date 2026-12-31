import ParameterFreeReaders.BuchholzIDFiniteWitness
import ParameterFreeReaders.BuchholzIDStructure

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz

def HeadReady : SourceHead Proof → Prop
  | .ordinary p => ∃ q,p 0=some q
  | .high μ _ eligible _ => ∀ q,eligible q ↔ RawIndex μ q
  | _ => True

theorem inversionReady (J : Proof → Proof) (n : Option Nat) {e : SourceHead Proof}
    (h : HeadReady e) : HeadReady (inversionHead J n e) := by
  cases e with
  | ordinary p =>
    cases hq : n.bind p
    · simp only [inversionHead,hq,HeadReady]
      obtain ⟨q,hq'⟩ := h
      exact ⟨J q,by simp [hq']⟩
    · simp [inversionHead,hq,HeadReady]
  | «axiom» | repetition | high => exact h

theorem reductionReady (R : Proof → Proof → Proof) (J : Nat → Proof → Proof)
    (x : Proof) (a : Bool) (selected : Option Nat) (k : Nat) (swap : Bool)
    {e : SourceHead Proof} (h : HeadReady e) :
    HeadReady (reductionHead R J x a selected k swap e) := by
  cases e with
  | «axiom» => cases a <;> trivial
  | repetition | high => exact h
  | ordinary p =>
    cases hq : selected.bind p
    · simp only [reductionHead,hq,HeadReady]
      obtain ⟨q,hq'⟩ := h
      exact ⟨R x q,by simp [hq']⟩
    · simp only [reductionHead,hq,HeadReady]
      cases swap <;> exact ⟨_,rfl⟩

theorem degreeReady (E : Proof → Proof) (cut : Proof → Proof → Proof)
    (c : Bool) {e : SourceHead Proof} (h : HeadReady e) :
    HeadReady (degreeHead E cut c e) := by
  cases e with
  | «axiom» | repetition | high => exact h
  | ordinary p =>
    obtain ⟨q,hq⟩ := h
    cases c with
    | false => exact ⟨E q,by simp [hq]⟩
    | true =>
      simp [degreeHead,hq]
      cases hr : p 1
      · exact ⟨E q,by simp [hq]⟩
      · trivial

theorem substitutionReady (c : ReplaceContext) (cc : Nat → ReplaceContext)
    (conj : Proof → Proof → Proof) (identity : Proof) (principal : Bool)
    {e : SourceHead Proof} (h : HeadReady e) :
    HeadReady (substitutionHead ReplaceContext.wrap conj c cc identity principal e) := by
  cases e with
  | «axiom» | repetition | high => exact h
  | ordinary p =>
    obtain ⟨q,hq⟩ := h
    cases principal with
    | false => exact ⟨(cc 0).wrap q,by simp [hq]⟩
    | true => simp [substitutionHead,hq,HeadReady,oneChild]

theorem collapseReady (σ : Nat) {e : SourceHead Proof} (h : HeadReady e) :
    HeadReady (collapseHead Proof.D σ e) := by
  cases e with
  | «axiom» | repetition => exact h
  | ordinary p =>
    obtain ⟨q,hq⟩ := h
    exact ⟨.D σ q,by simp [hq]⟩
  | high μ special eligible p =>
    by_cases hμ : μ<σ
    · simp only [collapseHead,hμ,↓reduceIte,HeadReady]; exact h
    · simp [collapseHead,hμ,HeadReady]

theorem Proof.headReady (B : Bank) (truth : Nat → List Nat → Bool) (h : Proof) :
    HeadReady (h.head B truth) := by
  induction h with
  | ax | ind => trivial
  | least i F t => intro q; rfl
  | conj A C x y ix iy => exact ⟨x,rfl⟩
  | disj A C r h ih | ex A t h ih | closure i t h ih => exact ⟨h,rfl⟩
  | all A h ih => exact ⟨_,rfl⟩
  | J C n h ih =>
    rw [Proof.invertHeadEq]
    exact inversionReady _ _ ih
  | R C x y ix iy =>
    cases hc : C.isArithmetic
    · rw [Proof.reduceHeadEq B truth C x y hc]
      exact reductionReady _ _ _ _ _ _ _ iy
    · simp only [Proof.head,Proof.expose,hc,↓reduceIte,Exposure.head]
      exact ⟨x,rfl⟩
  | E h ih =>
    rw [Proof.degreeHeadEq]
    exact degreeReady _ _ _ ih
  | S i F Pi h ih =>
    change HeadReady ((ReplaceContext.wrap ⟨i,F,Pi⟩ h).head B truth)
    rw [Proof.substituteHeadEq]
    exact substitutionReady _ _ _ _ _ ih
  | D σ h ih =>
    rw [Proof.collapseHeadEq]
    exact collapseReady _ ih

def HeadChildren (P : Proof → Prop) : SourceHead Proof → Prop
  | .axiom => True
  | .repetition q => P q
  | .ordinary p => ∀ n q,p n=some q → P q
  | .high _ s eligible p => P s ∧ ∀ q,eligible q → P (p q)

theorem Exposure.childrenHead (e : Exposure) (P : Proof → Prop) :
    e.children P ↔ HeadChildren P e.head := by cases e <;> rfl

theorem Proof.Dchildren (B : Bank) (truth : Nat → List Nat → Bool) (σ : Nat) (h : Proof) :
    HeadChildren (RawIndex σ) ((Proof.D σ h).head B truth) :=
  (Exposure.childrenHead _ _).mp (Proof.collapsedChildrenShape B truth σ h)

theorem Proof.DheadBound (B : Bank) (truth : Nat → List Nat → Bool) {σ μ : Nat}
    {h special : Proof} {eligible : Proof → Prop} {p : Proof → Proof}
    (he : (Proof.D σ h).head B truth=.high μ special eligible p) : μ<σ := by
  have hc := Proof.collapsedHeadExcludes B truth σ h
  cases hh : (Proof.D σ h).expose B truth with
  | ax | rep | ordinary => simp [Proof.head,hh,Exposure.head] at he
  | high i atom s E p' =>
    rw [hh] at hc
    simp [Proof.head,hh,Exposure.head] at he
    obtain ⟨rfl,_,_,_⟩ := he
    exact hc

def inversionSource (B : Bank) (truth : Nat → List Nat → Bool) (C : Formula) (n : Nat) :
    InversionSource Proof (Proof.head B truth) where
  J := Proof.J C n
  selected := fun h => (h.expose B truth).Jchoose C n
  valid := fun _ => True
  headEq := fun h _ => Proof.invertHeadEq B truth C n h
  repValid := fun _ _ => trivial
  ordValid := fun _ _ _ => trivial
  specialValid := fun _ _ => trivial
  genuineValid := fun _ _ _ => trivial

def reductionSource (B : Bank) (truth : Nat → List Nat → Bool) (C : Formula) :
    ReductionSource Proof (Proof.head B truth) where
  R := Proof.R C
  J := Proof.J C
  principalAx := fun h=>(h.expose B truth).principalAx C
  selected := fun h=>(h.expose B truth).Rchoose C
  invertIndex := fun h=>(h.expose B truth).Rinvert C
  swap := fun h=>(h.expose B truth).Rswap C
  valid := fun _ _ => C.isArithmetic=false
  headEq := fun x y h => Proof.reduceHeadEq B truth C x y h
  repValid := fun h _ => h
  ordValid := fun h _ _ => h
  specialValid := fun h _ => h
  genuineValid := fun h _ _ => h
  inversion := fun a x y _ _ _ _ _ _ _ w =>
    inversionMajorizer (inversionSource B truth C ((y.expose B truth).Rinvert C)) a x trivial w

def collapseSource (B : Bank) (truth : Nat → List Nat → Bool) :
    CollapseSource Proof (Proof.head B truth) where
  Dsrc := Proof.D
  valid := fun _ _ => True
  headEq := fun σ h _ => Proof.collapseHeadEq B truth σ h
  repValid := fun _ _ => trivial
  ordValid := fun _ _ _ => trivial
  highSpecialValid := fun _ _ => trivial
  highGenuineValid := fun _ _ _ => trivial
  collapseEligible := by
    intro σ h μ s E p hv he hσ
    have hc := Proof.headReady B truth h
    rw [he] at hc
    exact (hc (.D μ s)).mpr ⟨s,rfl⟩

theorem ReplaceContext.childIndex (B : Bank) (c : ReplaceContext) (e : Exposure) (n : Nat) :
    (e.childContext B c n).i=c.i := by
  cases e <;> try rfl
  rename_i rule p
  simp only [Exposure.childContext,OrdinaryRule.childContext]
  split <;> rfl

def substitutionSource (B : Bank) (truth : Nat → List Nat → Bool) (ν : Nat) :
    SubstitutionSource Proof ReplaceContext (Proof.head B truth) ν where
  S := ReplaceContext.wrap
  childContext := fun c h n => (h.expose B truth).childContext B c n
  conj := fun c h => (h.expose B truth).closureConj B c
  identity := fun c h => Proof.identity ((h.expose B truth).identityFormula c)
  principal := fun c h => (h.expose B truth).principalClosure c
  valid := fun c h => c.i≤ν ∧ RawIndex c.i h
  headEq := fun c h _ => Proof.substituteHeadEq B truth c h
  conjHead := by
    intro c h x y
    unfold Exposure.closureConj
    split <;> rfl
  repValid := by
    intro c h q hv he
    refine ⟨hv.1,?_⟩
    obtain ⟨r,rfl⟩ := hv.2
    have hc := Proof.Dchildren B truth c.i r
    rw [he] at hc
    exact hc
  ordValid := by
    intro c h p n q hv he hp
    have ei := ReplaceContext.childIndex B c (h.expose B truth) n
    refine ⟨by rw [ei]; exact hv.1,?_⟩
    rw [ei]
    obtain ⟨r,rfl⟩ := hv.2
    have hc := Proof.Dchildren B truth c.i r
    rw [he] at hc
    exact hc n q hp
  highBound := by
    intro c h μ s E p hv he
    obtain ⟨r,rfl⟩ := hv.2
    exact Nat.lt_of_lt_of_le (Proof.DheadBound B truth he) hv.1
  specialValid := by
    intro c h μ s E p hv he
    refine ⟨hv.1,?_⟩
    obtain ⟨r,rfl⟩ := hv.2
    have hc := Proof.Dchildren B truth c.i r
    rw [he] at hc
    exact hc.1
  genuineValid := by
    intro c h μ s E p q hv he hq
    refine ⟨hv.1,?_⟩
    obtain ⟨r,rfl⟩ := hv.2
    have hc := Proof.Dchildren B truth c.i r
    rw [he] at hc
    exact hc.2 q hq
  principalChild := by
    intro c h p hv he hp
    have hc := Proof.headReady B truth h
    rw [he] at hc
    exact hc
  finiteIdentity := fun c h _ => identityWitness B truth ((h.expose B truth).identityFormula c)

#print axioms inversionSource
#print axioms reductionSource
#print axioms collapseSource
#print axioms substitutionSource

end ParameterFreeReaders.Buchholz.ID
