import ParameterFreeReaders.BuchholzCountablePaths

namespace ParameterFreeReaders.Buchholz

/-- Only the outer list is constrained. Arguments may contain arbitrarily
higher indices; the finite-level candidate governs the domain of a tree. -/
def TopBound (i : Nat) : Term → Prop
  | .zero => True
  | .cons j _ t => j≤i ∧ TopBound i t

theorem topRaise {i j : Nat} (h : i≤j) {t : Term} (ht : TopBound i t) :
    TopBound j t := by
  induction t with
  | zero => trivial
  | cons k a t ia it => exact ⟨Nat.le_trans ht.1 h,it ht.2⟩

theorem topConcat {i : Nat} {a b : Term} (ha : TopBound i a) (hb : TopBound i b) :
    TopBound i (rawConcat a b) := by
  induction a with
  | zero => exact hb
  | cons j a t ia it => exact ⟨ha.1,it ha.2⟩

theorem topRepeat {i j : Nat} (h : j≤i) (a : Term) (n : Nat) :
    TopBound i (rawRepeat j a n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h,ih⟩

theorem highDomainBound {i μ : Nat} {t : Term} (h : TopBound i t)
    (hd : fundDomain t=.high μ) : μ<i := by
  induction t with
  | zero => cases hd
  | cons j a t ia it =>
    cases t with
    | cons k b u => exact it h.2 (by simpa only [fundDomain] using hd)
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => cases hd
        | succ j =>
          change FundDomain.high j=FundDomain.high μ at hd
          have hj := h.1
          cases hd
          omega
      | cons k b u =>
        simp only [fundDomain,FundDomain.collapse] at hd
        split at hd <;> try contradiction
        rename_i μ' _
        split at hd <;> try contradiction
        rename_i hlt
        cases hd
        exact Nat.lt_of_lt_of_le hlt h.1

/-- Numerical branches preserve the top-level bound. In a high branch
the selected principal has an outer index strictly below that bound. -/
theorem branchTop (i : Nat) (t : Term) (ht : TopBound i t) (z : FundIndex)
    (hz : (fundDomain t).admits z) : TopBound i (fundBranch t z) := by
  induction t with
  | zero => trivial
  | cons j a u ia iu =>
    cases u with
    | cons k b w =>
      rw [fundBranch]
      exact ⟨ht.1,iu ht.2 (by simpa only [fundDomain] using hz)⟩
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => rw [fundBranch]; trivial
        | succ j =>
          change (FundDomain.high j).admits z at hz
          cases z with
          | num n => cases hz
          | high v =>
            obtain ⟨a,rfl⟩ := hz
            rw [fundBranch]
            exact ⟨by have := ht.1; omega,trivial⟩
      | cons k b w =>
        rw [fundBranch]
        cases hd : fundDomain (.cons k b w) with
        | empty => simp [TopBound]
        | successor => simpa only using topRepeat ht.1 (fundBranch (.cons k b w) (.num 0)) (z.number+1)
        | numeric => simp [D,TopBound,ht.1]
        | high μ => by_cases h : μ<j <;> simp [h,D,TopBound,ht.1]

/-- A recursive majorization call is on a actual branch, or on the input
principal of a high-domain request. -/
def SubcallTarget (u t : Term) (z : FundIndex) : Prop :=
  u=fundBranch t z ∨ (∃ μ, fundDomain t=.high μ ∧ u=z.principal)

/-- The finite hierarchy of raw tree accessibility candidates. High
indices must already be accessible in the strictly lower candidate.
The definition does not inspect or quantify over source proofs. -/
def rawBank (i : Nat) (t : Term) : Prop :=
  TopBound i t ∧ Acc (fun u v =>
    ∃ z : FundIndex, (fundDomain v).admits z ∧
      (∀ μ, fundDomain v=.high μ →
        ∃ _h : μ<i, rawBank μ z.principal) ∧
      SubcallTarget u v z) t
termination_by i
decreasing_by assumption

def RawEdge (i : Nat) (u t : Term) : Prop :=
  ∃ z : FundIndex, (fundDomain t).admits z ∧
    (∀ μ, fundDomain t=.high μ → ∃ _h : μ<i, rawBank μ z.principal) ∧
    SubcallTarget u t z

theorem rawBank_iff (i : Nat) (t : Term) :
    rawBank i t ↔ TopBound i t ∧ Acc (RawEdge i) t := by
  rw [rawBank]
  rfl

theorem rawEdgeTop {i : Nat} {u t : Term} (h : RawEdge i u t)
    (ht : TopBound i t) : TopBound i u := by
  obtain ⟨z,hz,hg,br|⟨μ,hd,hi⟩⟩ := h
  · subst u; exact branchTop i t ht z hz
  · subst u
    obtain ⟨h,b⟩ := hg μ hd
    exact topRaise (Nat.le_of_lt h) ((rawBank_iff μ _).mp b).1

theorem bankRaise {i j : Nat} (hij : i≤j) {t : Term} (h : rawBank i t) :
    rawBank j t := by
  obtain ⟨ht,ha⟩ := (rawBank_iff i t).mp h
  clear h
  refine (rawBank_iff j t).mpr ⟨topRaise hij ht,?_⟩
  induction ha with
  | intro t hs ih =>
    constructor
    intro u hu
    obtain ⟨z,hz,hg,hsub⟩ := hu
    have he : RawEdge i u t :=
      ⟨z,hz,fun μ hd => by
        obtain ⟨_,hb⟩ := hg μ hd
        exact ⟨highDomainBound ht hd,hb⟩,hsub⟩
    exact ih _ he (rawEdgeTop he ht)

theorem bankZero (i : Nat) : rawBank i .zero := by
  apply (rawBank_iff i _).mpr
  refine ⟨trivial,Acc.intro _ ?_⟩
  intro u h
  obtain ⟨z,hz,_⟩ := h
  cases hz

theorem bankChild {i : Nat} {t u : Term} (ht : rawBank i t)
    (h : RawEdge i u t) : rawBank i u := by
  obtain ⟨hb,ha⟩ := (rawBank_iff i t).mp ht
  exact (rawBank_iff i u).mpr ⟨rawEdgeTop h hb,ha.inv h⟩

theorem bankIntro (i : Nat) (t : Term) (ht : TopBound i t)
    (h : ∀ u, RawEdge i u t → rawBank i u) : rawBank i t := by
  refine (rawBank_iff i t).mpr ⟨ht,Acc.intro _ ?_⟩
  intro u hu
  exact ((rawBank_iff i u).mp (h u hu)).2

theorem edgeConcat {i : Nat} {a t u : Term} (ht : t≠.zero)
    (h : RawEdge i u (rawConcat a t)) :
    (∃ b, RawEdge i b t ∧ u=rawConcat a b) ∨ RawEdge i u t := by
  obtain ⟨z,hz,hg,hsub⟩ := h
  rw [fundDomainConcat a t ht] at hz hg
  rcases hsub with br|⟨μ,hd,hi⟩
  · subst u
    exact Or.inl ⟨fundBranch t z,⟨z,hz,hg,Or.inl rfl⟩,fundBranchConcat a t ht z⟩
  · rw [fundDomainConcat a t ht] at hd
    exact Or.inr ⟨z,hz,hg,Or.inr ⟨μ,hd,hi⟩⟩

theorem bankConcat {i : Nat} {a b : Term} (ha : rawBank i a) (hb : rawBank i b) :
    rawBank i (rawConcat a b) := by
  obtain ⟨ht,hacc⟩ := (rawBank_iff i b).mp hb
  clear hb
  induction hacc with
  | intro b hs ih =>
    by_cases he : b=.zero
    · subst b; rwa [rawConcatZero]
    · apply bankIntro i _ (topConcat ((rawBank_iff i a).mp ha).1 ht)
      intro u hu
      rcases edgeConcat he hu with ⟨v,hv,rfl⟩|hh
      · exact ih v hv (rawEdgeTop hv ht)
      · exact (rawBank_iff i u).mpr ⟨rawEdgeTop hh ht,hs u hh⟩

theorem bankRepeat {i : Nat} {a : Term} (ha : rawBank i (D i a)) (n : Nat) :
    rawBank i (rawRepeat i a n) := by
  induction n with
  | zero => exact bankZero i
  | succ n ih => exact bankConcat ha ih

theorem bankLeaf (i : Nat) : rawBank i (D i .zero) := by
  refine bankIntro i (D i .zero) ⟨Nat.le_refl _,trivial⟩ ?_
  intro u he
  obtain ⟨z,hz,hg,br|⟨μ,hd,hi⟩⟩ := he
  · subst u
    cases i with
    | zero =>
      simp only [D,fundBranch]
      exact bankZero 0
    | succ i =>
      obtain ⟨_,hb⟩ := hg i rfl
      rw [D,fundBranch]
      exact bankRaise (Nat.le_succ i) hb
  · subst u
    obtain ⟨h,b⟩ := hg μ hd
    exact bankRaise (Nat.le_of_lt h) b

theorem bankSeed (i : Nat) : rawBank i (highSeed i) := by
  cases i with
  | succ i => exact bankLeaf _
  | zero =>
    refine bankIntro 0 (highSeed 0) ⟨Nat.le_refl _,trivial⟩ ?_
    intro u h
    obtain ⟨z,hz,_,br|⟨μ,hd,hi⟩⟩ := h
    · subst u
      change (FundDomain.numeric).admits z at hz
      cases z with
      | high u => cases hz
      | num n =>
        have eq : fundBranch (highSeed 0) (.num n)=numeralWord (n+1) := (numericSeedBranch n).target
        rw [eq]
        exact bankRepeat (bankLeaf 0) (n+1)
    · change FundDomain.numeric=FundDomain.high μ at hd; cases hd

theorem bankWrap {j : Nat} {t : Term} (h : rawBank j t) :
    ∀ i, rawBank i (D i t) := by
  obtain ⟨ht,ha⟩ := (rawBank_iff j t).mp h
  clear h
  induction ha with
  | intro t hs ih =>
    intro i
    cases t with
    | zero => exact bankLeaf i
    | cons k a b =>
      refine bankIntro i _ ⟨Nat.le_refl _,trivial⟩ ?_
      intro u he
      obtain ⟨z,hz,hg,hsub⟩ := he
      rcases hsub with br|⟨μ,hd,hi⟩
      · subst u
        have htne : (Term.cons k a b)≠.zero := by intro h; cases h
        have hdom := fundDomainD i htne
        rw [hdom] at hz hg
        rw [D,fundBranch]
        have child (w : FundIndex) (hw : (fundDomain (.cons k a b)).admits w)
            (hh : ∀ μ, fundDomain (.cons k a b)=.high μ → rawBank μ w.principal) :
            ∀ d, rawBank d (D d (fundBranch (.cons k a b) w)) := by
          have edge : RawEdge j (fundBranch (.cons k a b) w) (.cons k a b) :=
            ⟨w,hw,fun μ hd => ⟨highDomainBound ht hd,hh μ hd⟩,Or.inl rfl⟩
          exact ih _ edge (rawEdgeTop edge ht)
        cases hd : fundDomain (.cons k a b) with
        | empty => exact False.elim (nonzeroDomain htne hd)
        | successor =>
          have w := child (.num 0) (by rw [hd]; rfl) (fun μ h => by rw [hd] at h; cases h) i
          exact bankRepeat w (z.number+1)
        | numeric =>
          have hw : (fundDomain (.cons k a b)).admits z := by
            rw [hd]
            simpa [hd,FundDomain.collapse] using hz
          exact child z hw (fun μ h => by rw [hd] at h; cases h) i
        | high μ =>
          by_cases hl : μ<i
          · simp only [hl,↓reduceIte]
            have hw : (fundDomain (.cons k a b)).admits z := by
              rw [hd]
              simpa [hd,FundDomain.collapse,hl] using hz
            have hh : rawBank μ z.principal := by
              obtain ⟨_,h⟩ := hg μ (by simp [hd,FundDomain.collapse,hl])
              exact h
            exact child z hw (fun d h => by rw [hd] at h; cases h; exact hh) i
          · simp only [hl,↓reduceIte]
            let U (n : Nat) : Term := Nat.rec (highSeed μ)
              (fun _ u => D μ (fundBranch (.cons k a b) (.high u))) n
            have uPrincipal : ∀ n, ∃ c, U n = D μ c :=
              collapsedIterPrincipal μ (.cons k a b)
            have uh (n : Nat) : rawBank μ (U n) := by
              induction n with
              | zero => exact bankSeed μ
              | succ n hn =>
                have hw : (fundDomain (.cons k a b)).admits (.high (U n)) := by
                  rw [hd]
                  exact uPrincipal n
                exact child (.high (U n)) hw (fun d h => by rw [hd] at h; cases h; exact hn) μ
            have hw : (fundDomain (.cons k a b)).admits (.high (U z.number)) := by
              rw [hd]
              exact uPrincipal _
            exact child (.high (U z.number)) hw
              (fun d h => by rw [hd] at h; cases h; exact uh _) i
      · subst u
        obtain ⟨h,b⟩ := hg μ hd
        exact bankRaise (Nat.le_of_lt h) b

theorem allRawBank (i : Nat) (t : Term) (ht : TopBound i t) : rawBank i t := by
  induction t generalizing i with
  | zero => exact bankZero i
  | cons j a t ia it =>
    -- The argument has a finite outer index bound; it can be much higher.
    have bound (a : Term) : ∃ N, TopBound N a := by
      induction a with
      | zero => exact ⟨0,trivial⟩
      | cons j b u ib iu =>
        obtain ⟨N,hN⟩ := iu
        exact ⟨max j N,Nat.le_max_left _ _,topRaise (Nat.le_max_right _ _) hN⟩
    obtain ⟨N,hN⟩ := bound a
    exact bankConcat (bankRaise ht.1 (bankWrap (ia N hN) j)) (it i ht.2)

theorem rawRestrictedAccessible (i : Nat) (t : Term) (ht : TopBound i t) :
    Acc (fun u t => Nonempty (RestrictedStep t u)) t := by
  have ha := ((rawBank_iff i t).mp (allRawBank i t ht)).2
  induction ha with
  | intro t hs ih =>
    constructor
    intro u hu
    obtain ⟨s⟩ := hu
    have edge : RawEdge i u t := ⟨s.index,s.admitted,fun μ h => by
      refine ⟨highDomainBound ht h,?_⟩
      rw [s.highFixed μ h]
      exact bankSeed μ,Or.inl s.target.symm⟩
    exact ih u edge (rawEdgeTop edge ht)

/-- Every finite raw term has a finite outer sort, with no restriction on
the indices nested inside its arguments. -/
theorem rawFiniteBound (t : Term) : ∃ i, TopBound i t := by
  induction t with
  | zero => exact ⟨0,trivial⟩
  | cons j a t ia it =>
    obtain ⟨i,hi⟩ := it
    exact ⟨max j i,Nat.le_max_left _ _,topRaise (Nat.le_max_right _ _) hi⟩

def RawBranch (u t : Term) : Prop :=
  ∃ z : FundIndex, (fundDomain t).admits z ∧ u=fundBranch t z

theorem admitHighBank {t : Term} {μ : Nat} {z : FundIndex}
    (hd : fundDomain t=.high μ) (hz : (fundDomain t).admits z) :
    rawBank μ z.principal := by
  rw [hd] at hz
  cases z with
  | num n => cases hz
  | high v =>
    obtain ⟨a,rfl⟩ := hz
    exact allRawBank μ (D μ a) ⟨Nat.le_refl _,trivial⟩

theorem actualRawEdge {i : Nat} {u t : Term} (ht : TopBound i t)
    (h : RawBranch u t) : RawEdge i u t := by
  obtain ⟨z,hz,h⟩ := h
  exact ⟨z,hz,fun μ hd => ⟨highDomainBound ht hd,admitHighBank hd hz⟩,Or.inl h⟩

/-- The exact raw finite fundamental-tree relation is well founded,
including all high-principal indices, not just the restricted seeds.
No legality or ordinal-comparison well-foundedness is assumed. -/
theorem rawBranchAccessible (i : Nat) (t : Term) (ht : TopBound i t) :
    Acc RawBranch t := by
  have ha := ((rawBank_iff i t).mp (allRawBank i t ht)).2
  induction ha with
  | intro t hs ih =>
    constructor
    intro u hu
    have edge := actualRawEdge ht hu
    exact ih u edge (rawEdgeTop edge ht)

theorem rawBranchWellFounded : WellFounded RawBranch :=
  ⟨fun t => by
    obtain ⟨i,hi⟩ := rawFiniteBound t
    exact rawBranchAccessible i t hi⟩

def RawSubcall (u t : Term) : Prop :=
  ∃ z : FundIndex, (fundDomain t).admits z ∧ SubcallTarget u t z

theorem actualRawSubcall {i : Nat} {u t : Term} (ht : TopBound i t)
    (h : RawSubcall u t) : RawEdge i u t := by
  obtain ⟨z,hz,h⟩ := h
  exact ⟨z,hz,fun μ hd => ⟨highDomainBound ht hd,admitHighBank hd hz⟩,h⟩

theorem rawSubcallAccessible (i : Nat) (t : Term) (ht : TopBound i t) :
    Acc RawSubcall t := by
  have ha := ((rawBank_iff i t).mp (allRawBank i t ht)).2
  induction ha with
  | intro t hs ih =>
    constructor
    intro u hu
    have edge := actualRawSubcall ht hu
    exact ih u edge (rawEdgeTop edge ht)

/-- Well-foundedness also permits calls on an eligible high *input*
majorizer. This supplies the complete recursion guard for Good. -/
theorem rawSubcallWellFounded : WellFounded RawSubcall :=
  ⟨fun t => by
    obtain ⟨i,hi⟩ := rawFiniteBound t
    exact rawSubcallAccessible i t hi⟩

abbrev RawCalls := Relation.TransGen RawSubcall

theorem rawCallsWellFounded : WellFounded RawCalls := rawSubcallWellFounded.transGen

theorem RestrictedStep.rawSubcall {t u : Term} (s : RestrictedStep t u) :
    RawSubcall u t :=
  ⟨s.index,s.admitted,Or.inl s.target.symm⟩

theorem RestrictedPath.rawCalls {t u : Term} (p : RestrictedPath t u)
    (h : p.indices≠[]) : RawCalls u t := by
  induction p with
  | same t => exact False.elim (h rfl)
  | step s p ih =>
    cases p with
    | same => exact .single s.rawSubcall
    | step s' p' => exact .tail (ih (by simp [RestrictedPath.indices])) s.rawSubcall

theorem actualBranchCall {t : Term} {z : FundIndex} (h : (fundDomain t).admits z) :
    RawCalls (fundBranch t z) t := .single ⟨z,h,Or.inl rfl⟩

theorem actualHighInputCall {t : Term} {z : FundIndex} {μ : Nat}
    (h : (fundDomain t).admits z) (hd : fundDomain t=.high μ) :
    RawCalls z.principal t := .single ⟨z,h,Or.inr ⟨μ,hd,rfl⟩⟩

#print axioms rawCallsWellFounded
#print axioms RestrictedPath.rawCalls
#print axioms rawSubcallWellFounded
#print axioms rawBranchWellFounded
#print axioms bankWrap
#print axioms allRawBank
#print axioms rawRestrictedAccessible
#print axioms rawBank_iff
#print axioms bankConcat
#print axioms bankSeed
#print axioms bankRaise
#print axioms bankZero

end ParameterFreeReaders.Buchholz
