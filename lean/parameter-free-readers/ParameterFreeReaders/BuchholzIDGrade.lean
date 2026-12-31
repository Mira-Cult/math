import ParameterFreeReaders.BuchholzIDRawSource

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz

/-- Exposed-high envelope of actual raw proof terms. Dσ truncates this
envelope structurally; hidden higher-rank source inside it is permitted. -/
def Proof.grade : Proof → Nat
  | .ax _ | .ind .. => 0
  | .least i _ _ => i+1
  | .conj _ _ x y | .R _ x y => max x.grade y.grade
  | .disj _ _ _ h | .all _ h | .ex _ _ h | .closure _ _ h | .J _ _ h | .S _ _ _ h
  | .E h => h.grade
  | .D σ _ => σ

theorem Proof.gradeSubst (h : Proof) (f : Nat → NTerm) :
    (h.subst f).grade=h.grade := by
  induction h generalizing f <;> simp [Proof.subst,grade, *]

theorem Proof.identityGrade (p : Formula) : (Proof.identity p).grade=0 := by
  induction p <;> simp [Proof.identity,Proof.grade, *]

theorem Proof.inductionGrade (F : Formula) (n : Nat) : (Proof.inductionProof F n).grade=0 := by
  induction n with
  | zero => exact identityGrade _
  | succ n ih => simp [Proof.inductionProof,Proof.grade,ih,identityGrade]

def HeadGrade (m : Nat) : SourceHead Proof → Prop
  | .axiom => True
  | .repetition q => q.grade≤m
  | .ordinary p => ∀ n q,p n=some q → q.grade≤m
  | .high μ s _ p => μ<m ∧ s.grade≤m ∧ ∀ q,RawIndex μ q → (p q).grade≤m

theorem HeadGrade.mono {m n : Nat} {e : SourceHead Proof} (h : HeadGrade m e) (hn : m≤n) :
    HeadGrade n e := by
  cases e with
  | «axiom» => trivial
  | repetition q => exact Nat.le_trans h hn
  | ordinary p => intro k q hq; exact Nat.le_trans (h k q hq) hn
  | high μ s E p => exact ⟨Nat.lt_of_lt_of_le h.1 hn,Nat.le_trans h.2.1 hn,
      fun q hq=>Nat.le_trans (h.2.2 q hq) hn⟩

theorem HeadGrade.map {m n : Nat} {e : SourceHead Proof} (h : HeadGrade m e)
    (hf : ∀ q,q.grade≤m → (f q).grade≤n) (hn : m≤n) :
    HeadGrade n (match e with
      | .axiom => .axiom
      | .repetition q => .repetition (f q)
      | .ordinary p => .ordinary (fun n => (p n).map f)
      | .high μ s E p => .high μ (f s) E (fun q=>f (p q))) := by
  cases e with
  | «axiom» => trivial
  | repetition q => exact hf q h
  | ordinary p =>
    intro k q hq
    change (p k).map f=some q at hq
    cases hp : p k with
    | none => simp [hp] at hq
    | some r =>
      have e : f r=q := by simpa [hp] using hq
      subst q; exact hf r (h k r hp)
  | high μ s E p => exact ⟨Nat.lt_of_lt_of_le h.1 hn,hf s h.2.1,
      fun q hq=>hf (p q) (h.2.2 q hq)⟩

theorem inversionGrade (C : Formula) (n : Nat) (s : Option Nat)
    {m : Nat} {e : SourceHead Proof} (hg : HeadGrade m e) :
    HeadGrade m (inversionHead (Proof.J C n) s e) := by
  cases e with
  | «axiom» | repetition | high => exact HeadGrade.map hg (fun _ h=>h) (Nat.le_refl _)
  | ordinary p =>
    cases hp : s.bind p with
    | none =>
      simp only [inversionHead,hp]
      exact HeadGrade.map hg (fun _ h=>h) (Nat.le_refl _)
    | some q =>
      let k := s.getD 0
      have hk : p k=some q := by
        cases hs : s with
        | none => simp [hs] at hp
        | some i => simpa [k,hs] using hp
      simpa [inversionHead,hp,HeadGrade,Proof.grade] using hg k q hk

theorem reductionGrade (C : Formula) (x : Proof) (a : Bool) (s : Option Nat) (k : Nat) (swap : Bool)
    {m : Nat} {e : SourceHead Proof} (hg : HeadGrade m e) (hx : x.grade≤m) :
    HeadGrade m (reductionHead (Proof.R C) (Proof.J C) x a s k swap e) := by
  cases e with
  | «axiom» => cases a <;> simp [reductionHead,HeadGrade,hx]
  | repetition | high =>
    exact HeadGrade.map hg (fun q h=>by change max x.grade q.grade≤m; omega) (Nat.le_refl _)
  | ordinary p =>
    cases hp : s.bind p with
    | none =>
      simp only [reductionHead,hp]
      exact HeadGrade.map hg (fun q h=>by change max x.grade q.grade≤m; omega) (Nat.le_refl _)
    | some q =>
      let i := s.getD 0
      have hi : p i=some q := by
        cases hs : s with
        | none => simp [hs] at hp
        | some j => simpa [i,hs] using hp
      have hq := hg i q hi
      simp only [reductionHead,hp,HeadGrade]
      have hR : (Proof.R C x q).grade≤m := by change max x.grade q.grade≤m; omega
      intro j r hr
      cases swap
      · cases j with
        | zero =>
          have eq : Proof.J C k x=r := Option.some.inj hr
          subst r; exact hx
        | succ j =>
          cases j with
          | zero =>
            have eq : Proof.R C x q=r := Option.some.inj hr
            subst r; exact hR
          | succ j => cases hr
      · cases j with
        | zero =>
          have eq : Proof.R C x q=r := Option.some.inj hr
          subst r; exact hR
        | succ j =>
          cases j with
          | zero =>
            have eq : Proof.J C k x=r := Option.some.inj hr
            subst r; exact hx
          | succ j => cases hr

theorem degreeGrade (C : Formula) (complex : Bool) {m : Nat} {e : SourceHead Proof}
    (hg : HeadGrade m e) :
    HeadGrade m (degreeHead Proof.E (Proof.R C) complex e) := by
  cases e with
  | «axiom» | repetition | high => exact HeadGrade.map hg (fun _ h=>h) (Nat.le_refl _)
  | ordinary p =>
    cases complex with
    | false => exact HeadGrade.map hg (fun _ h=>h) (Nat.le_refl _)
    | true =>
      cases hx : p 0 <;> cases hy : p 1 <;> simp only [degreeHead,hx,hy,HeadGrade]
      · exact HeadGrade.map hg (fun _ h=>h) (Nat.le_refl _)
      · exact HeadGrade.map hg (fun _ h=>h) (Nat.le_refl _)
      · exact HeadGrade.map hg (fun _ h=>h) (Nat.le_refl _)
      · have h₀ := hg 0 _ hx
        have h₁ := hg 1 _ hy
        change max _ _≤m
        exact Nat.max_le.mpr ⟨h₀,h₁⟩

theorem Exposure.closureConjGrade (B : Bank) (c : ReplaceContext) (e : Exposure) (x y : Proof) :
    (e.closureConj B c x y).grade=max x.grade y.grade := by
  unfold closureConj
  split <;> rfl

theorem substitutionGrade (B : Bank) (c : ReplaceContext) (e : Exposure)
    {m : Nat} (hg : HeadGrade m e.head) :
    HeadGrade m (substitutionHead ReplaceContext.wrap (e.closureConj B c)
      c (e.childContext B c) (Proof.identity (e.identityFormula c)) (e.principalClosure c) e.head) := by
  cases e with
  | ax | rep | high => exact HeadGrade.map hg (fun _ h=>h) (Nat.le_refl _)
  | ordinary r p =>
    have mapped : ∀ n q,(p n).map ((Exposure.ordinary r p).childContext B c n).wrap=some q → q.grade≤m := by
      intro n q hq
      cases hp : p n with
      | none => simp [hp] at hq
      | some u =>
        have he : ((Exposure.ordinary r p).childContext B c n).wrap u=q := by simpa [hp] using hq
        subst q; exact hg n u hp
    by_cases hc : (Exposure.ordinary r p).principalClosure c
    · cases hp : p 0 with
      | none => simpa [substitutionHead,hc,hp,Exposure.head,HeadGrade] using mapped
      | some q =>
        simp only [substitutionHead,Exposure.head,hc,↓reduceIte,hp,HeadGrade]
        intro n u hu
        cases n with
        | zero =>
          have eq := Option.some.inj hu
          subst u
          rw [Exposure.closureConjGrade,Proof.identityGrade]
          exact Nat.max_le.mpr ⟨hg 0 q hp,Nat.zero_le _⟩
        | succ n => cases hu
    · simpa [substitutionHead,hc,Exposure.head,HeadGrade] using mapped

theorem collapseGrade (σ : Nat) (e : SourceHead Proof) :
    HeadGrade σ (collapseHead Proof.D σ e) := by
  cases e with
  | «axiom» => trivial
  | repetition => exact Nat.le_refl _
  | ordinary p =>
    intro n q h
    change (p n).map (Proof.D σ)=some q at h
    cases hp : p n with
    | none => simp [hp] at h
    | some r =>
      have e : Proof.D σ r=q := by simpa [hp] using h
      subst q
      exact Nat.le_refl _
  | high μ s E p =>
    by_cases h : μ<σ
    · simp only [collapseHead,h,↓reduceIte,HeadGrade,Proof.grade]
      exact ⟨trivial,Nat.le_refl _,fun _ _=>Nat.le_refl _⟩
    · simp [collapseHead,h,HeadGrade,Proof.grade]

/-- The actual exposed head and every actual child stay in the finite
high-level envelope. At a high input the broad raw outer-D class
provides the necessary lower envelope without any logical Pos premise. -/
theorem Proof.headGrade (B : Bank) (truth : Nat → List Nat → Bool) (h : Proof) :
    HeadGrade h.grade (h.head B truth) := by
  induction h with
  | ax => trivial
  | ind F t =>
    change (Proof.inductionProof F (t.eval (fun _=>0))).grade≤0
    rw [Proof.inductionGrade]; exact Nat.le_refl _
  | least i F t =>
    refine ⟨Nat.lt_succ_self _,Nat.zero_le _,?_⟩
    intro q hq
    obtain ⟨r,rfl⟩ := hq
    exact Nat.le_succ _
  | conj A C x y ix iy =>
    intro n q hq
    cases n with
    | zero =>
      have e : x=q := Option.some.inj hq
      subst q; exact Nat.le_max_left _ _
    | succ n =>
      cases n with
      | zero =>
        have e : y=q := Option.some.inj hq
        subst q; exact Nat.le_max_right _ _
      | succ n => cases hq
  | disj A C right h ih | ex A t h ih | closure i t h ih =>
    intro n q hq
    cases n with
    | zero => have e : h=q := Option.some.inj hq; subst q; exact Nat.le_refl _
    | succ n => cases hq
  | all A h ih =>
    intro n q hq
    have e : h.subst (argSub (.num n))=q := Option.some.inj hq
    subst q; rw [Proof.gradeSubst]; exact Nat.le_refl _
  | J C n h ih =>
    rw [Proof.grade,Proof.invertHeadEq]
    exact inversionGrade _ _ _ ih
  | R C x y ix iy =>
    cases hc : C.isArithmetic
    · rw [Proof.grade,Proof.reduceHeadEq B truth C x y hc]
      exact reductionGrade _ _ _ _ _ _ (iy.mono (Nat.le_max_right _ _)) (Nat.le_max_left _ _)
    · simp only [Proof.head,Proof.expose,hc,↓reduceIte,Exposure.head,HeadGrade,Proof.grade]
      intro n q hq
      cases n with
      | zero => have e : x=q := Option.some.inj hq; subst q; exact Nat.le_max_left _ _
      | succ n =>
        cases n with
        | zero => have e : y=q := Option.some.inj hq; subst q; exact Nat.le_max_right _ _
        | succ n => cases hq
  | E h ih =>
    rw [Proof.grade,Proof.degreeHeadEq]
    exact degreeGrade _ _ ih
  | S i F Pi h ih =>
    change HeadGrade h.grade ((ReplaceContext.wrap ⟨i,F,Pi⟩ h).head B truth)
    rw [Proof.substituteHeadEq]
    exact substitutionGrade _ _ _ ih
  | D σ h ih =>
    rw [Proof.grade,Proof.collapseHeadEq]
    exact collapseGrade _ _

#print axioms Proof.headGrade

end ParameterFreeReaders.Buchholz.ID
