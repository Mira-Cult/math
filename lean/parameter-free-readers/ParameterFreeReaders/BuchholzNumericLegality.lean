import ParameterFreeReaders.BuchholzDefaultLegality

namespace ParameterFreeReaders.Buchholz

def CoveredGen (i : Nat) (t u : Term) : Prop :=
  ∃ v∈G i t,u=v ∨ LT u v

def CoveredOrBelow (i : Nat) (t u : Term) : Prop :=
  CoveredGen i t u ∨ LT u t

theorem highIterGenCover {t : Term} {μ i : Nat} (hd : fundDomain t=.high μ)
    (ht : Legal t) (n : Nat) {u : Term} (hu : u∈G i (highIter μ t n)) :
    CoveredOrBelow i t u := by
  induction n generalizing u with
  | zero =>
    have hs := seedO μ i u hu
    obtain ⟨b,hb⟩ := seedPrincipal μ
    have hl : Legal (D μ b) := hb ▸ seedLegal μ
    have dom := highInputDominates b hd ht hl
    have hb' := fundBranchStrict t (.high (D μ b)) (by rw [hd]; exact ⟨b,rfl⟩)
    rw [hb] at hs
    rcases dom with h|h
    · exact Or.inr (trans hs (trans h hb'))
    · exact Or.inr (trans (h ▸ hs) hb')
  | succ n ih =>
    change u∈G i (D μ (fundBranch t (.high (highIter μ t n)))) at hu
    by_cases hμ : μ<i
    · simp [D,G,hμ] at hu
    · simp [D,G,hμ] at hu
      obtain ⟨b,hb⟩ := highIterPrincipal μ t n
      rw [hb] at hu
      rcases hu with rfl|hu
      · exact Or.inr (fundBranchStrict t (.high (D μ b)) (by rw [hd]; exact ⟨b,rfl⟩))
      · rcases highGenCover b hd hu with h|h
        · exact Or.inl h
        · rw [← hb] at h
          exact ih h

theorem highIterBranchCover {t : Term} {μ i : Nat} (hd : fundDomain t=.high μ)
    (ht : Legal t) (n : Nat) {u : Term} (hu : u∈G i (fundBranch t (.high (highIter μ t n)))) :
    CoveredOrBelow i t u := by
  obtain ⟨b,hb⟩ := highIterPrincipal μ t n
  rw [hb] at hu
  rcases highGenCover b hd hu with h|h
  · exact Or.inl h
  · rw [← hb] at h
    exact highIterGenCover hd ht n h

theorem repeatGenerator {i j : Nat} {a u : Term} (n : Nat)
    (h : u∈G i (rawRepeat j a n)) : u∈G i (D j a) := by
  induction n with
  | zero => simp [rawRepeat,G] at h
  | succ n ih =>
    simp only [rawRepeat,G,List.mem_append] at h
    rcases h with h|h
    · simpa [D,G] using h
    · exact ih h

theorem wrapperCover {i j : Nat} {a b u : Term} (hab : LT b a)
    (h : ∀ u∈G i b,CoveredOrBelow i a u) (hu : u∈G i (D j b)) :
    CoveredGen i (D j a) u := by
  by_cases hj : j<i
  · simp [D,G,hj] at hu
  · simp [D,G,hj] at hu
    rcases hu with rfl|hu
    · exact ⟨a,by simp [D,G,hj],Or.inr hab⟩
    · rcases h u hu with ⟨v,hv,hle⟩|h
      · exact ⟨v,by simp [D,G,hj,hv],hle⟩
      · exact ⟨a,by simp [D,G,hj],Or.inr h⟩

/-- Every generator of a numerical or successor branch is dominated
by an actual generator of its original term, including the nested
collapsed high iteration. -/
theorem numericGenCover {i : Nat} {t : Term} (ht : Legal t) (n : Nat)
    (ha : (fundDomain t).admits (.num n)) {u : Term}
    (hu : u∈G i (fundBranch t (.num n))) : CoveredGen i t u := by
  induction t generalizing n u with
  | zero => cases ha
  | cons j a t ia it =>
    cases t with
    | cons k c t =>
      rw [fundBranch] at hu
      simp only [G,List.mem_append] at hu
      rcases hu with hu|hu
      · exact ⟨u,by simp only [G,List.mem_append]; exact Or.inl hu,Or.inl rfl⟩
      · obtain ⟨v,hv,hle⟩ := it ht.2.1 n ha hu
        exact ⟨v,by simp only [G,List.mem_append]; exact Or.inr (by simpa only [G,List.mem_append] using hv),hle⟩
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => rw [fundBranch] at hu; simp [G] at hu
        | succ j => cases ha
      | cons k c t =>
        rw [fundBranch] at hu
        cases hd : fundDomain (.cons k c t) with
        | empty => exact False.elim (nonzeroDomain (by intro h;cases h) hd)
        | successor =>
          have hs : (fundDomain (.cons k c t)).admits (.num 0) := by rw [hd]; rfl
          have hlt := fundBranchStrict _ _ hs
          apply wrapperCover hlt (fun v hv=>Or.inl (ia ht.1 0 hs hv))
          rw [hd] at hu
          exact repeatGenerator _ hu
        | numeric =>
          have hs : (fundDomain (.cons k c t)).admits (.num n) := by rw [hd]; trivial
          rw [hd] at hu
          exact wrapperCover (fundBranchStrict _ _ hs) (fun v hv=>Or.inl (ia ht.1 n hs hv)) hu
        | high μ =>
          have houter : fundDomain (.cons j (.cons k c t) .zero)=(FundDomain.high μ).collapse j := by
            rw [fundDomain,hd]
          rw [houter] at ha
          by_cases hj : μ<j
          · simp [FundDomain.collapse,hj,FundDomain.admits] at ha
          · rw [hd] at hu
            simp only [hj,↓reduceIte] at hu
            let v := highIter μ (.cons k c t) n
            have hv := highIterPrincipal μ (.cons k c t) n
            have hlt : LT (fundBranch (.cons k c t) (.high v)) (.cons k c t) :=
              fundBranchStrict _ _ (by rw [hd]; exact hv)
            exact wrapperCover hlt (fun u hu=>highIterBranchCover hd ht.1 n hu) hu

theorem rawRepeatBefore (i : Nat) (a : Term) {k l : Nat} (h : k<l) :
    LT (rawRepeat i a k) (rawRepeat i a l) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => omega
    | succ l => exact .zero
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l => exact .tail (ih (by omega))

theorem highIterIncreasing {t : Term} {μ σ : Nat} (hd : fundDomain t=.high μ)
    (ht : Legal t) (ho : O σ t) (hσ : σ≤μ) {k l : Nat} (h : k<l) :
    LT (highIter μ t k) (highIter μ t l) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases he : k=l
    · subst l; exact (highIterLegal hd ht ho hσ k).2.2.2
    · exact trans (ih (by omega)) (highIterLegal hd ht ho hσ l).2.2.2

/-- The literal numerical fundamental sequence of a legal term is
strictly increasing. The genuine high iteration handles the collapsed
case; no ordinal interpretation or global WF assumption is used. -/
theorem numericIncreasing {t : Term} (ht : Legal t) (hd : fundDomain t=.numeric)
    {k l : Nat} (h : k<l) : LT (fundBranch t (.num k)) (fundBranch t (.num l)) := by
  induction t with
  | zero => cases hd
  | cons j a t ia it =>
    cases t with
    | cons m c t => rw [fundBranch,fundBranch]; exact .tail (it ht.2.1 hd)
    | zero =>
      cases a with
      | zero => cases j <;> cases hd
      | cons m c t =>
        rw [fundBranch,fundBranch]
        cases hdom : fundDomain (.cons m c t) with
        | empty => cases (nonzeroDomain (t:=.cons m c t) (by intro e;cases e) hdom)
        | successor => simp only [FundIndex.number]; exact rawRepeatBefore _ _ (by omega)
        | numeric => exact .arg (ia ht.1 hdom)
        | high μ =>
          have hσ : j≤μ := by
            have h' := hd
            rw [fundDomain,hdom] at h'
            by_cases hh : μ<j
            · simp [FundDomain.collapse,hh] at h'
            · omega
          simp only [show ¬ μ<j by omega,↓reduceIte,FundIndex.number]
          exact .arg (highMonotone hdom (highIterIncreasing hdom ht.1 ht.2.2.1 hσ h))

/-- Generator-bound preservation under every admitted numerical
branch, not just branch zero. Every new generator is dominated by an
old one; a strictly positive numerical branch lies above every old
generator below the original term. -/
theorem numericOPreserves {t : Term} (ht : Legal t) (i n : Nat) (ho : O i t)
    (ha : (fundDomain t).admits (.num n)) : O i (fundBranch t (.num n)) := by
  cases hd : fundDomain t with
  | empty | high => rw [hd] at ha; cases ha
  | successor =>
    rw [hd] at ha
    change n=0 at ha
    subst n
    have hdef := fundDefaultExact t
    rw [hd] at hdef
    change fundBranch t (.num 0)=defaultStep t at hdef
    rw [hdef]
    exact defaultOPreserves ht i ho
  | numeric =>
    have hdef := fundDefaultExact t
    rw [hd] at hdef
    change fundBranch t (.num 0)=defaultStep t at hdef
    cases n with
    | zero => rw [hdef]; exact defaultOPreserves ht i ho
    | succ n =>
      have hn := numericIncreasing ht hd (show 0<n+1 by omega)
      rw [hdef] at hn
      intro u hu
      obtain ⟨v,hv,hle⟩ := numericGenCover ht (n+1) ha hu
      have hvo := oldGenLEDefault hv (ho v hv)
      have hvn : LT v (fundBranch t (.num (n+1))) := by
        rcases hvo with h|h
        · exact trans h hn
        · exact h.symm ▸ hn
      rcases hle with rfl|h
      · exact hvn
      · exact trans h hvn

theorem legalRepeat {j : Nat} {a : Term} (ha : Legal (D j a)) (n : Nat) :
    Legal (rawRepeat j a n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ha.1,ih,ha.2.2.1,?_⟩
    cases n <;> simp [headLE,rawRepeat]

/-- Every admitted numerical fundamental branch of a legal conventional
Buchholz term is legal. This is the actual comparator and term grammar
used by the raw finite-ID proof label compiler. -/
theorem numericLegal {t : Term} (ht : Legal t) (n : Nat)
    (ha : (fundDomain t).admits (.num n)) : Legal (fundBranch t (.num n)) := by
  induction t generalizing n with
  | zero => cases ha
  | cons j a t ia it =>
    cases t with
    | cons k c t =>
      have hstep := fundBranchStrict (.cons k c t) (.num n) ha
      rw [fundBranch]
      exact ⟨ht.1,it ht.2.1 n ha,ht.2.2.1,headLEDecreases ht.2.2.2 hstep⟩
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => rw [fundBranch]; trivial
        | succ j => cases ha
      | cons k c t =>
        cases hd : fundDomain (.cons k c t) with
        | empty => exact False.elim (nonzeroDomain (by intro e;cases e) hd)
        | successor =>
          have hs : (fundDomain (.cons k c t)).admits (.num 0) := by rw [hd]; rfl
          rw [fundBranch,hd]
          apply legalRepeat
          exact ⟨ia ht.1 0 hs,trivial,numericOPreserves ht.1 j 0 ht.2.2.1 hs,trivial⟩
        | numeric =>
          have hs : (fundDomain (.cons k c t)).admits (.num n) := by rw [hd]; trivial
          rw [fundBranch,hd]
          exact ⟨ia ht.1 n hs,trivial,numericOPreserves ht.1 j n ht.2.2.1 hs,trivial⟩
        | high μ =>
          have houter : fundDomain (.cons j (.cons k c t) .zero)=(FundDomain.high μ).collapse j := by
            rw [fundDomain,hd]
          rw [houter] at ha
          by_cases hj : μ<j
          · simp [FundDomain.collapse,hj,FundDomain.admits] at ha
          · exact collapsedNumericalLegal hd (by omega) ht n

#print axioms numericGenCover
#print axioms numericIncreasing
#print axioms numericOPreserves
#print axioms numericLegal

end ParameterFreeReaders.Buchholz
