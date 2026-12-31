import ParameterFreeReaders.BuchholzHighBranchLegality

namespace ParameterFreeReaders.Buchholz

theorem nodesPositive {t : Term} (ht : t≠.zero) : 0<nodes t := by
  cases t with
  | zero => contradiction
  | cons => simp [nodes]; omega

/-- No term in the interval between the actual default branch and the
original term can have fewer principal nodes than the branch. This
holds even for raw terms, and includes the D₁0 -> D₀1 exceptional step. -/
theorem defaultGap {t u : Term} (hu : LT u t) (hn : ¬LT u (defaultStep t)) :
    nodes (defaultStep t)≤nodes u := by
  induction t generalizing u with
  | zero => cases hu
  | cons j a t ia it =>
    cases t with
    | cons k c t =>
      rw [defaultStep] at hn ⊢
      cases hu with
      | zero => exact False.elim (hn .zero)
      | index h => exact False.elim (hn (.index h))
      | arg h => exact False.elim (hn (.arg h))
      | tail h =>
        have hh := it h (fun h'=>hn (.tail h'))
        simp [nodes] at hh ⊢
        omega
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => exact Nat.zero_le _
        | succ j =>
          cases j with
          | zero =>
            change ¬LT u (D 0 (D 0 .zero)) at hn
            change 2≤nodes u
            cases hu with
            | zero => exact False.elim (hn .zero)
            | index h =>
              have hj : _=0 := Nat.lt_one_iff.mp h
              subst_vars
              rename_i a t
              have ha : a≠.zero := by intro e; subst a; exact hn (.arg .zero)
              have hp := nodesPositive ha
              simp [nodes]; omega
            | arg h => cases h
            | tail h => cases h
          | succ j =>
            change 1≤nodes u
            have hu' : u≠.zero := by intro e; subst u; exact hn .zero
            exact nodesPositive hu'
      | cons k c t =>
        rw [defaultStep] at hn ⊢
        cases hu with
        | zero => exact False.elim (hn .zero)
        | index h => exact False.elim (hn (.index h))
        | arg h =>
          have hh := ia h (fun h'=>hn (.arg h'))
          simp [D,nodes] at hh ⊢
          omega
        | tail h => cases h

theorem defaultGenCover (i : Nat) {t : Term} (ht : Legal t) {u : Term}
    (hu : u∈G i (defaultStep t)) :
    (∃ v∈G i t,u=v ∨ LT u v) ∨ LT u t := by
  induction t with
  | zero => simp [defaultStep,G] at hu
  | cons j a t ia it =>
    cases t with
    | cons k c t =>
      rw [defaultStep] at hu
      simp only [G,List.mem_append] at hu ⊢
      rcases hu with h|h
      · exact Or.inl ⟨u,Or.inl h,Or.inl rfl⟩
      · rcases it ht.2.1 h with ⟨v,hv,hle⟩|h
        · exact Or.inl ⟨v,Or.inr (by simpa only [G,List.mem_append] using hv),hle⟩
        · exact Or.inr (trans h (legalTailLT ht))
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => simp [defaultStep,G] at hu
        | succ j =>
          change u∈G i (highSeed j) at hu
          exact Or.inr (trans (seedO j i u hu)
            (defaultStepStrict (.cons (j+1) .zero .zero) (by intro e;cases e)))
      | cons k c t =>
        rw [defaultStep] at hu
        simp only [D,G,List.append_nil] at hu
        by_cases hj : j<i
        · simp [hj] at hu
        · simp [hj] at hu
          rcases hu with he|h
          · subst u
            exact Or.inl ⟨.cons k c t,by simp [G,hj],
              Or.inr (defaultStepStrict _ (by intro e;cases e))⟩
          · rcases ia ht.1 h with ⟨v,hv,hle⟩|h
            · exact Or.inl ⟨v,by
                change v∈(if j<i then [] else (.cons k c t)::G i (.cons k c t))++G i .zero
                simp only [hj,↓reduceIte,G,List.append_nil,List.mem_cons]
                exact Or.inr (by simpa only [G] using hv),hle⟩
            · exact Or.inl ⟨.cons k c t,by simp [G,hj],Or.inr h⟩

theorem defaultOPreserves {t : Term} (ht : Legal t) (i : Nat) (ho : O i t) :
    O i (defaultStep t) := by
  intro u hu
  have hl : LT u t := by
    rcases defaultGenCover i ht hu with ⟨v,hv,he|h⟩|h
    · subst u; exact ho v hv
    · exact trans h (ho v hv)
    · exact h
  by_cases h : LT u (defaultStep t)
  · exact h
  · have hh := defaultGap hl h
    have hs := generatorNodes i _ hu
    omega

theorem defaultLegal {t : Term} (ht : Legal t) : Legal (defaultStep t) := by
  induction t with
  | zero => trivial
  | cons j a t ia it =>
    cases t with
    | cons k c t =>
      rw [defaultStep]
      exact ⟨ht.1,it ht.2.1,ht.2.2.1,headLEDecreases ht.2.2.2
        (defaultStepStrict _ (by intro e;cases e))⟩
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => trivial
        | succ j => exact seedLegal j
      | cons k c t =>
        rw [defaultStep]
        exact ⟨ia ht.1,trivial,defaultOPreserves ht.1 j ht.2.2.1,trivial⟩

theorem defaultNodesLower (t : Term) : nodes t≤nodes (defaultStep t)+1 := by
  induction t with
  | zero => simp [nodes,defaultStep]
  | cons j a t ia it =>
    cases t with
    | cons k c t =>
      rw [defaultStep]
      simp [nodes] at it ⊢
      omega
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero => decide
        | succ j => cases j <;> simp [nodes,defaultStep,highSeed,D]
      | cons k c t =>
        rw [defaultStep]
        simp [D,nodes] at ia ⊢
        omega

/-- When the default step actually removes a node, strict interval
intermediates must contain strictly more nodes than its result. -/
theorem defaultDeletionGap {t u : Term}
    (hs : nodes (defaultStep t)<nodes t)
    (hl : LT (defaultStep t) u) (hu : LT u t) :
    nodes (defaultStep t)<nodes u := by
  induction t generalizing u with
  | zero => cases hu
  | cons j a t ia it =>
    cases t with
    | cons k c t =>
      rw [defaultStep] at hs hl ⊢
      cases hu with
      | zero => cases hl
      | index h => exact False.elim (irrefl _ (trans hl (.index h)))
      | arg h => exact False.elim (irrefl _ (trans hl (.arg h)))
      | tail h =>
        cases hl with
        | index h' => omega
        | arg h' => exact False.elim (irrefl _ h')
        | tail h' =>
          have hs' : nodes (defaultStep (.cons k c t))<nodes (.cons k c t) := by
            simp only [nodes] at hs ⊢
            omega
          have hh := it hs' h' h
          simp [nodes] at hh ⊢
          omega
    | zero =>
      cases a with
      | zero =>
        cases j with
        | zero =>
          cases hu with
          | zero => cases hl
          | index h => omega
          | arg h => cases h
          | tail h => cases h
        | succ j =>
          cases j <;> simp [defaultStep,highSeed,D,nodes] at hs
      | cons k c t =>
        rw [defaultStep] at hs hl ⊢
        change LT (.cons j (defaultStep (.cons k c t)) .zero) u at hl
        cases hu with
        | zero => cases hl
        | index h => exact False.elim (irrefl _ (trans hl (.index h)))
        | arg h =>
          cases hl with
          | index h' => omega
          | arg h' =>
            have hs' : nodes (defaultStep (.cons k c t))<nodes (.cons k c t) := by
              simp [D,nodes] at hs ⊢
              omega
            have hh := ia hs' h' h
            simp [D,nodes] at hh ⊢
            omega
          | tail h' =>
            cases h'
            simp [D,nodes]; omega
        | tail h => cases h

/-- Every old generator strictly below its source is at most the
literal default branch. This is the key numerical-sequence comparison;
it uses the subterm node bound, not ambient ordinal arithmetic. -/
theorem oldGenLEDefault {t : Term} {i : Nat} {u : Term}
    (hg : u∈G i t) (hu : LT u t) :
    LT u (defaultStep t) ∨ u=defaultStep t := by
  rcases trichotomy u (defaultStep t) with h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · have hn : ¬LT u (defaultStep t) := fun hh=>irrefl _ (trans h hh)
    have hgap := defaultGap hu hn
    have hsize := generatorNodes i t hg
    have hlower := defaultNodesLower t
    have hdel : nodes (defaultStep t)<nodes t := by omega
    have hstrict := defaultDeletionGap hdel h hu
    omega

#print axioms oldGenLEDefault
#print axioms defaultGap
#print axioms defaultOPreserves
#print axioms defaultLegal

end ParameterFreeReaders.Buchholz
