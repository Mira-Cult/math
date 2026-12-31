import ParameterFreeReaders.BuchholzRawAccessibility
import ParameterFreeReaders.BuchholzWords

namespace ParameterFreeReaders.Buchholz

def nodes : Term → Nat
  | .zero => 0
  | .cons _ a t => 1+nodes a+nodes t

theorem generatorNodes (i : Nat) (a : Term) {u : Term} (h : u∈G i a) :
    nodes u<nodes a := by
  induction a with
  | zero => simp [G] at h
  | cons j a t ia it =>
    simp only [G,List.mem_append] at h
    rcases h with h|h
    · by_cases hj : j<i
      · simp [hj] at h
      · simp [hj] at h
        rcases h with rfl|h
        · simp [nodes]; omega
        · have hh := ia h
          simp [nodes]; omega
    · have hh := it h
      simp [nodes]; omega

/-- A nonzero high input replaces the distinguished high leaf. Every
raw term strictly between the resulting branch and the original term
must duplicate the complete context of that leaf and hence cannot
have fewer principal nodes than the original term. -/
theorem highGap {a : Term} {μ : Nat} {b u : Term}
    (hd : fundDomain a=.high μ) (hu : LT u a)
    (hn : ¬LT u (fundBranch a (.high (D μ b)))) :
    nodes a≤nodes u := by
  induction a generalizing u with
  | zero => cases hd
  | cons j a t ia it =>
    cases t with
    | cons k c t =>
      have ht : fundDomain (.cons k c t)=.high μ := hd
      rw [fundBranch] at hn
      cases hu with
      | zero => exact False.elim (hn .zero)
      | index h => exact False.elim (hn (.index h))
      | arg h => exact False.elim (hn (.arg h))
      | tail h =>
        have hh := it ht h (fun h' => hn (.tail h'))
        simp [nodes] at hh ⊢
        omega
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => cases hd
        | succ j =>
          change FundDomain.high j=.high μ at hd
          cases hd
          rw [fundBranch] at hn
          cases u with
          | zero => exact False.elim (hn .zero)
          | cons k c t => simp [nodes]; omega
      | cons k c t =>
        have hh : fundDomain (.cons k c t)≠.empty := nonzeroDomain (by intro h; cases h)
        simp only [fundDomain,FundDomain.collapse] at hd
        cases hdom : fundDomain (.cons k c t) <;> simp [hdom] at hd
        rename_i i
        by_cases hi : i<j
        · simp [hi] at hd
          subst i
          rw [fundBranch,hdom] at hn
          simp only [hi,↓reduceIte] at hn
          cases hu with
          | zero => exact False.elim (hn .zero)
          | index h => exact False.elim (hn (.index h))
          | arg h =>
            have h' := ia hdom h (fun h' => hn (.arg h'))
            simp [nodes] at h' ⊢
            omega
          | tail h => cases h
        · simp [hi] at hd

/-- Original generators of a high term satisfying O_i are already
strictly below every nonzero high branch; this follows from the
node-count gap and does not require a semantic ordinal interpretation. -/
theorem highOriginalGenerators {a : Term} {μ i : Nat} {b : Term}
    (hd : fundDomain a=.high μ) (ho : O i a) (u : Term) (h : u∈G i a) :
    LT u (fundBranch a (.high (D μ b))) := by
  have hs := generatorNodes i a h
  by_cases hn : LT u (fundBranch a (.high (D μ b)))
  · exact hn
  · have hh := highGap hd (ho u h) hn
    omega

theorem highGenCover {a : Term} {μ i : Nat} (b : Term)
    (hd : fundDomain a=.high μ) {u : Term}
    (hu : u∈G i (fundBranch a (.high (D μ b)))) :
    (∃ v∈G i a,u=v ∨ LT u v) ∨ u∈G i (D μ b) := by
  induction a with
  | zero => cases hd
  | cons j a t ia it =>
    cases t with
    | cons k c t =>
      have hdom : fundDomain (.cons k c t)=.high μ := hd
      rw [fundBranch] at hu
      simp only [G,List.mem_append] at hu ⊢
      rcases hu with h|h
      · exact Or.inl ⟨u,Or.inl h,Or.inl rfl⟩
      · rcases it hdom h with ⟨v,hv,hle⟩|h'
        · exact Or.inl ⟨v,Or.inr (by simpa only [G,List.mem_append] using hv),hle⟩
        · exact Or.inr h'
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => cases hd
        | succ j =>
          change FundDomain.high j=.high μ at hd
          cases hd
          rw [fundBranch] at hu
          exact Or.inr hu
      | cons k c t =>
        simp only [fundDomain,FundDomain.collapse] at hd
        cases hdom : fundDomain (.cons k c t) <;> simp [hdom] at hd
        rename_i l
        by_cases hh : l<j
        · simp [hh] at hd
          subst l
          rw [fundBranch,hdom] at hu
          simp only [hh,↓reduceIte,D,G,List.append_nil] at hu
          by_cases hj : j<i
          · simp [hj] at hu
          · simp [hj] at hu
            rcases hu with rfl|hu
            · have hbranch := fundBranchStrict (.cons k c t) (.high (D μ b))
                (by rw [hdom]; exact ⟨b,rfl⟩)
              exact Or.inl ⟨.cons k c t,by simp [G,hj],Or.inr hbranch⟩
            · rcases ia hdom hu with ⟨v,hv,hle⟩|h
              · exact Or.inl ⟨v,by
                  change v ∈ (if j<i then [] else (.cons k c t)::G i (.cons k c t)) ++ G i .zero
                  simp only [hj,↓reduceIte,G,List.append_nil,List.mem_cons]
                  exact Or.inr (by simpa only [G] using hv),hle⟩
              · exact Or.inr h
        · simp [hh] at hd

theorem highOTransfer {a : Term} {μ i : Nat} (b : Term)
    (hd : fundDomain a=.high μ) (ho : O i a)
    (hz : ∀ u∈G i (D μ b), LT u (fundBranch a (.high (D μ b)))) :
    O i (fundBranch a (.high (D μ b))) := by
  intro u hu
  rcases highGenCover b hd hu with ⟨v,hv,he|hle⟩|h
  · subst u; exact highOriginalGenerators hd ho v hv
  · exact trans hle (highOriginalGenerators hd ho v hv)
  · exact hz u h

theorem headLEDecreases {i : Nat} {a t u : Term} (ht : headLE i a t)
    (h : LT u t) : headLE i a u := by
  cases h with
  | zero => trivial
  | index h =>
    rcases ht with ht|⟨ht,_⟩ <;> exact Or.inl (by omega)
  | arg h =>
    rcases ht with ht|⟨ht,hb|hb⟩
    · exact Or.inl ht
    · exact Or.inr ⟨ht,Or.inl (trans h hb)⟩
    · exact Or.inr ⟨ht,Or.inl (hb ▸ h)⟩
  | tail h => exact ht

/-- Legal high substitution: a legal inserted principal, strictly lower
level than the high leaf, preserves legality. Retained D_j wrappers
have j>μ, so the inserted principal contributes no G_j generators. -/
theorem highLegal {a : Term} {μ : Nat} {b : Term}
    (hd : fundDomain a=.high μ) (ha : Legal a) (hb : Legal (D μ b)) :
    Legal (fundBranch a (.high (D μ b))) := by
  induction a with
  | zero => cases hd
  | cons j a t ia it =>
    cases t with
    | cons k c t =>
      have hdom : fundDomain (.cons k c t)=.high μ := hd
      have hstep : LT (fundBranch (.cons k c t) (.high (D μ b))) (.cons k c t) :=
        fundBranchStrict _ _ (by rw [hdom]; exact ⟨b,rfl⟩)
      rw [fundBranch]
      exact ⟨ha.1,it hdom ha.2.1,ha.2.2.1,headLEDecreases ha.2.2.2 hstep⟩
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => cases hd
        | succ j =>
          change FundDomain.high j=.high μ at hd
          cases hd
          rw [fundBranch]
          exact hb
      | cons k c t =>
        simp only [fundDomain,FundDomain.collapse] at hd
        cases hdom : fundDomain (.cons k c t) <;> simp [hdom] at hd
        rename_i i
        by_cases hh : i<j
        · simp [hh] at hd
          subst i
          rw [fundBranch,hdom]
          simp only [hh,↓reduceIte]
          exact ⟨ia hdom ha.1,trivial,highOTransfer b hdom ha.2.2.1 (by
            intro u hu; simp [D,G,hh] at hu),trivial⟩
        · simp [hh] at hd

theorem highMonotone {a : Term} {μ : Nat} {u v : Term}
    (hd : fundDomain a=.high μ) (h : LT u v) :
    LT (fundBranch a (.high u)) (fundBranch a (.high v)) := by
  induction a with
  | zero => cases hd
  | cons j a t ia it =>
    cases t with
    | cons k c t =>
      rw [fundBranch,fundBranch]
      exact .tail (it hd)
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => cases hd
        | succ j =>
          rw [fundBranch,fundBranch]
          exact h
      | cons k c t =>
        simp only [fundDomain,FundDomain.collapse] at hd
        cases hdom : fundDomain (.cons k c t) <;> simp [hdom] at hd
        rename_i i
        by_cases hh : i<j
        · simp [hh] at hd
          subst i
          rw [fundBranch,fundBranch,hdom]
          simp only [hh,↓reduceIte]
          exact .arg (ia hdom)
        · simp [hh] at hd

theorem legalTailLT {i : Nat} {a t : Term} (h : Legal (.cons i a t)) :
    LT t (.cons i a t) := by
  induction t generalizing i a with
  | zero => exact .zero
  | cons j b u ib iu =>
    rcases h.2.2.2 with hj|⟨rfl,hb|rfl⟩
    · exact .index hj
    · exact .arg hb
    · exact .tail (iu h.2.1)

theorem highInputDominates {a : Term} {μ : Nat} (b : Term)
    (hd : fundDomain a=.high μ) (ha : Legal a) (hb : Legal (D μ b)) :
    LT (D μ b) (fundBranch a (.high (D μ b))) ∨
      D μ b=fundBranch a (.high (D μ b)) := by
  induction a with
  | zero => cases hd
  | cons j a t ia it =>
    cases t with
    | cons k c t =>
      have hdom : fundDomain (.cons k c t)=.high μ := hd
      have hl := highLegal hd ha hb
      rw [fundBranch] at hl ⊢
      have htail := legalTailLT hl
      rcases it hdom ha.2.1 with ht|ht
      · exact Or.inl (trans ht htail)
      · exact Or.inl (ht ▸ htail)
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => cases hd
        | succ j => rw [fundBranch]; exact Or.inr rfl
      | cons k c t =>
        simp only [fundDomain,FundDomain.collapse] at hd
        cases hdom : fundDomain (.cons k c t) <;> simp [hdom] at hd
        rename_i i
        by_cases hh : i<j
        · simp [hh] at hd
          subst i
          rw [fundBranch,hdom]
          simp only [hh,↓reduceIte]
          exact Or.inl (.index hh)
        · simp [hh] at hd

theorem seedLegal (μ : Nat) : Legal (highSeed μ) := by
  cases μ with
  | zero =>
    exact ⟨⟨trivial,trivial,by intro u hu; simp [G] at hu,trivial⟩,trivial,
      by intro u hu; simp [D,G] at hu; subst u; exact .zero,trivial⟩
  | succ μ =>
    exact ⟨trivial,trivial,by intro u hu; simp [G] at hu,trivial⟩

theorem seedO (μ i : Nat) : O i (highSeed μ) := by
  intro u hu
  cases μ with
  | zero =>
    cases i with
    | zero =>
      simp [highSeed,D,G] at hu
      rcases hu with rfl|rfl
      · exact .arg .zero
      · exact .zero
    | succ i => simp [highSeed,D,G] at hu
  | succ μ =>
    by_cases h : μ+1<i
    · simp [highSeed,D,G,h] at hu
    · simp [highSeed,D,G,h] at hu
      subst u; exact .zero

theorem O_mono {i j : Nat} (h : i≤j) {t : Term} (ho : O i t) : O j t :=
  fun u hu=>ho u (G_mono h t hu)

def highIter (μ : Nat) (a : Term) (n : Nat) : Term :=
  Nat.rec (highSeed μ) (fun _ u => D μ (fundBranch a (.high u))) n

theorem highIterPrincipal (μ : Nat) (a : Term) (n : Nat) :
    ∃ b,highIter μ a n=D μ b := collapsedIterPrincipal μ a n

theorem highIterStepNonempty {a : Term} {μ : Nat} (hd : fundDomain a=.high μ)
    (ha : Legal a) : Legal (highSeed μ) →
    LT (highSeed μ) (highIter μ a 1) := by
  intro hl
  obtain ⟨b,hb⟩ := seedPrincipal μ
  have hb' : Legal (D μ b) := hb ▸ hl
  have dom := highInputDominates b hd ha hb'
  rw [← hb] at dom
  cases μ with
  | zero =>
    have h1 : LT (D 0 .zero) (highSeed 0) := .arg .zero
    change LT (highSeed 0) (D 0 (fundBranch a (.high (highSeed 0))))
    rcases dom with h|h
    · exact .arg (trans h1 h)
    · exact .arg (h ▸ h1)
  | succ μ =>
    change LT (D (μ+1) .zero) (D (μ+1) (fundBranch a (.high (highSeed (μ+1)))))
    rcases dom with h|h
    · exact .arg (trans .zero h)
    · exact .arg (h ▸ LT.zero)

/-- The genuine collapsed high sequence remains legal and preserves
the generator bound at the collapsing level. Each iteration is
strictly increasing in the inserted high principal. -/
theorem highIterLegal {a : Term} {μ σ : Nat} (hd : fundDomain a=.high μ)
    (ha : Legal a) (ho : O σ a) (hσ : σ≤μ) (n : Nat) :
    Legal (highIter μ a n) ∧
      Legal (fundBranch a (.high (highIter μ a n))) ∧
      O σ (fundBranch a (.high (highIter μ a n))) ∧
      LT (highIter μ a n) (highIter μ a (n+1)) := by
  induction n with
  | zero =>
    have hl := seedLegal μ
    obtain ⟨b,hb⟩ := seedPrincipal μ
    have hb' : Legal (D μ b) := hb ▸ hl
    have dom := highInputDominates b hd ha hb'
    have hleg := highLegal hd ha hb'
    have hO : O σ (fundBranch a (.high (D μ b))) := highOTransfer b hd ho (fun u hu=>by
      have hs := seedO μ σ u (by rw [hb]; exact hu)
      rw [hb] at hs
      rcases dom with ht|he
      · exact trans hs ht
      · exact he ▸ hs)
    rw [← hb] at hleg hO
    exact ⟨hl,hleg,hO,highIterStepNonempty hd ha hl⟩
  | succ n ih =>
    let x := highIter μ a n
    let L := fundBranch a (.high x)
    have hlegal : Legal (D μ L) := ⟨ih.2.1,trivial,O_mono hσ ih.2.2.1,trivial⟩
    have hleg := highLegal (b:=L) hd ha hlegal
    have hstep : LT L (fundBranch a (.high (D μ L))) := highMonotone hd ih.2.2.2
    have hO := highOTransfer L hd ho (fun u hu=>by
      simp [D,G,show ¬ μ<σ by omega] at hu
      rcases hu with rfl|hu
      · exact hstep
      · exact trans (ih.2.2.1 u hu) hstep)
    exact ⟨hlegal,hleg,hO,.arg hstep⟩

theorem collapsedNumericalLegal {a : Term} {μ σ : Nat} (hd : fundDomain a=.high μ)
    (hσ : σ≤μ) (h : Legal (D σ a)) (n : Nat) :
    Legal (fundBranch (D σ a) (.num n)) := by
  have hiter := highIterLegal hd h.1 h.2.2.1 hσ n
  cases a with
  | zero => cases hd
  | cons i b t =>
    rw [D,fundBranch,hd]
    simp only [show ¬ μ<σ by omega,↓reduceIte,FundIndex.number]
    exact ⟨hiter.2.1,trivial,hiter.2.2.1,trivial⟩

#print axioms highMonotone
#print axioms highIterLegal
#print axioms collapsedNumericalLegal
#print axioms highGenCover
#print axioms highOTransfer
#print axioms highLegal
#print axioms highGap
#print axioms highOriginalGenerators

end ParameterFreeReaders.Buchholz
