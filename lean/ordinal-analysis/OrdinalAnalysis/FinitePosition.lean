import OrdinalAnalysis.Strategies
import OrdinalAnalysis.Notation
set_option autoImplicit false
universe finiteRank
namespace OrdinalAnalysis.FinitePosition
/-- The initial omega part of an arbitrary computable omega+1 copy:
a fixed greatest point and natural positions, preserved strictly
on genuine descending edges. The strategy does not need to compute
the positions, only an independently supplied numerical upper bound. -/
structure OmegaCopy (lt : Nat → Nat → Prop) where
  top : Nat
  position : Nat → Nat
  top_not_below : ∀ x, ¬ lt top x
  pos_descends : ∀ x y, x ≠ top → y ≠ top → lt y x → position y < position x

theorem fail_within {lt : Nat → Nat → Prop} (D : OmegaCopy lt)
    (b : Nat → Nat) (bound : ∀ x, x≠D.top → D.position x ≤ b x)
    (f : Nat → Nat) :
    ∃ i, i < b (f 1)+2 ∧ ¬ lt (f (i+1)) (f i) := by
  classical
  apply Classical.byContradiction
  intro no
  have pass : ∀ i, i < b (f 1)+2 → lt (f (i+1)) (f i) := by
    intro i hi
    apply Classical.byContradiction
    intro h
    exact no ⟨i,hi,h⟩
  have h1 : f 1 ≠ D.top := by
    intro e
    have a := pass 0 (by omega)
    change lt (f 1) (f 0) at a
    rw [e] at a
    exact D.top_not_below _ a
  have invariant : ∀ k, k ≤ b (f 1)+1 →
      f (1+k) ≠ D.top ∧ D.position (f (1+k)) + k ≤ D.position (f 1) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨h1,by simp⟩
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      have step := pass (1+k) (by omega)
      have neq : f (1+k+1) ≠ D.top := by
        intro e
        rw [e] at step
        exact D.top_not_below _ step
      have d := D.pos_descends (f (1+k)) (f (1+k+1)) prev.1 neq step
      refine ⟨by simpa [Nat.add_assoc] using neq,?_⟩
      change D.position (f (1+k+1)) + (k+1) ≤ D.position (f 1)
      omega
  have contradiction := (invariant (b (f 1)+1) (by omega)).2
  have b1 := bound (f 1) h1
  omega

abbrev Batch := {q : List Nat // q ≠ []}

abbrev problem (lt : Nat → Nat → Prop) : ReadingProblem where
  Oracle := Nat → Nat
  Request := Batch
  Reply := List Nat
  Answer := Nat
  respond := fun f q => q.val.map f
  correct := fun f i => ¬ lt (f (i+1)) (f i)

def firstBatch : Batch := ⟨[0,1],by simp⟩
def secondBatch (m : Nat) : Batch := ⟨List.range' 2 (m+1),by simp [List.range'_succ]⟩

def findFailure (lt : Nat → Nat → Prop) [DecidableRel lt] (l : List Nat) : Option Nat :=
  (List.range (l.length-1)).find? (fun i =>
    decide (¬ lt (l[i+1]?.getD 0) (l[i]?.getD 0)))

def strategy (lt : Nat → Nat → Prop) [DecidableRel lt] (b : Nat → Nat) :
    (problem lt).Strategy :=
  fun t =>
    match t with
    | [] => .request firstBatch
    | [(_,r)] => .request (secondBatch (b (r[1]?.getD 0)))
    | (_,r)::(_,r')::_ => .answer ((findFailure lt (r++r')).getD 0)

theorem values (f : Nat → Nat) (m : Nat) :
    [f 0,f 1] ++ (secondBatch m).val.map f = (List.range (m+3)).map f := by
  have e : ([0,1] : List Nat) = List.range' 0 2 := rfl
  change [f 0,f 1] ++ (List.range' 2 (m+1)).map f = _
  change ([0,1] : List Nat).map f ++ (List.range' 2 (m+1)).map f = _
  rw [e,← List.map_append]
  have a : List.range' 0 2 ++ List.range' 2 (m+1) = List.range' 0 (2+(m+1)) := by
    exact List.range'_append (s:=0) (m:=2) (n:=m+1) (step:=1)
  rw [a,List.range_eq_range']
  have n : 2+(m+1)=m+3 := by omega
  rw [n]

theorem lookup_values (f : Nat → Nat) {n i : Nat} (hi : i<n) :
    ((List.range n).map f)[i]?.getD 0 = f i := by
  have h : i < ((List.range n).map f).length := by simpa using hi
  rw [List.getElem?_eq_getElem h]
  simp [List.getElem_map]

theorem findFailure_correct {lt : Nat → Nat → Prop} [DecidableRel lt]
    (D : OmegaCopy lt) (b : Nat → Nat)
    (bound : ∀ x, x≠D.top → D.position x ≤ b x)
    (f : Nat → Nat) :
    ¬ lt (f (((findFailure lt ((List.range (b (f 1)+3)).map f)).getD 0)+1))
      (f ((findFailure lt ((List.range (b (f 1)+3)).map f)).getD 0)) := by
  let n := b (f 1)+3
  obtain ⟨i,hi,fail⟩ := fail_within D b bound f
  generalize e : findFailure lt ((List.range n).map f) = a
  cases a with
  | none =>
    unfold findFailure at e
    have missing := List.find?_eq_none.mp e i (by
      apply List.mem_range.mpr
      simp [n]
      omega)
    have hi1 : i+1<n := by dsimp [n]; omega
    have hi0 : i<n := by omega
    rw [lookup_values f hi1,lookup_values f hi0] at missing
    exact False.elim (missing (by simpa using fail))
  | some j =>
    unfold findFailure at e
    have ok := List.find?_eq_some_iff_append.mp e
    obtain ⟨a,z,lengthEq,prior⟩ := ok.2
    have mem : j ∈ List.range (((List.range n).map f).length-1) := by
      rw [lengthEq]
      simp
    have hj := List.mem_range.mp mem
    simp only [List.length_map,List.length_range] at hj
    have hj1 : j+1<n := by omega
    have hj0 : j<n := by omega
    have sound := ok.1
    rw [lookup_values f hj1,lookup_values f hj0] at sound
    simpa using sound

/-- The first successful bounded scan result is a genuine failure,
both endpoints lie in the scanned prefix, and every earlier edge passes. -/
theorem findFailure_first {lt : Nat→Nat→Prop} [DecidableRel lt]
    (f : Nat→Nat) (n i : Nat) (h : findFailure lt ((List.range n).map f)=some i) :
    i+1<n ∧ ¬lt (f (i+1)) (f i) ∧ ∀ j, j<i → lt (f (j+1)) (f j) := by
  rw [findFailure,List.find?_eq_some_iff_getElem] at h
  obtain ⟨sound,j,hj,eq,prior⟩ := h
  simp only [List.length_map,List.length_range] at hj
  have e : j=i := by simpa using eq
  subst j
  have hi₁ : i+1<n := by omega
  have hi₀ : i<n := by omega
  refine ⟨hi₁,by simpa [List.getElem?_map,List.getElem?_range,hi₁,hi₀] using sound,?_⟩
  intro k hk
  have hk₁ : k+1<n := by omega
  have hk₀ : k<n := by omega
  have hp := prior k hk
  simpa [List.getElem?_map,List.getElem?_range,hk₁,hk₀] using hp

/-- The actual bounded search never uses the default result under the
finite-position promise. -/
theorem findFailure_exists {lt : Nat→Nat→Prop} [DecidableRel lt]
    (D : OmegaCopy lt) (b : Nat→Nat)
    (bound : ∀ x, x≠D.top → D.position x≤b x) (f : Nat→Nat) :
    ∃ i, findFailure lt ((List.range (b (f 1)+3)).map f)=some i := by
  obtain ⟨i,hi,fail⟩ := fail_within D b bound f
  cases h : findFailure lt ((List.range (b (f 1)+3)).map f) with
  | some j => exact ⟨j,rfl⟩
  | none =>
    unfold findFailure at h
    have missing := List.find?_eq_none.mp h i (by simp; omega)
    have hi1 : i+1<b (f 1)+3 := by omega
    have hi0 : i<b (f 1)+3 := by omega
    rw [lookup_values f hi1,lookup_values f hi0] at missing
    exact False.elim (missing (by simpa using fail))

/-- Literal transcript record: both addressed position and returned value
occur at the same index of one actual request/reply pair. -/
def recorded {lt : Nat→Nat→Prop} (t : (problem lt).Transcript) (i x : Nat) : Prop :=
  ∃ qr∈t, ∃ k : Nat, (show Batch from qr.1).val[k]?=some i ∧ (show List Nat from qr.2)[k]?=some x

theorem first_output {lt : Nat→Nat→Prop} [DecidableRel lt]
    (D : OmegaCopy lt) (b : Nat→Nat)
    (bound : ∀ x, x≠D.top → D.position x≤b x) (f : Nat→Nat)
    (t : (problem lt).Transcript) (i : Nat) (ht : (problem lt).Reachable (strategy lt b) f t)
    (ha : strategy lt b t=.answer i) :
    (¬lt (f (i+1)) (f i) ∧ ∀ j, j<i → lt (f (j+1)) (f j)) ∧
      recorded t i (f i) ∧ recorded t (i+1) (f (i+1)) := by
  let t1 : (problem lt).Transcript := [(firstBatch,[f 0,f 1])]
  let t2 : (problem lt).Transcript := [(firstBatch,[f 0,f 1]),
    (secondBatch (b (f 1)),(secondBatch (b (f 1))).val.map f)]
  have only : ∀ u, (problem lt).Reachable (strategy lt b) f u → u=[] ∨ u=t1 ∨ u=t2 := by
    intro u h
    induction h with
    | initial => exact Or.inl rfl
    | @query u q hr hq ih =>
      rcases ih with e|e|e
      · subst u
        have eq : q=firstBatch := (ReadingProblem.Action.request.inj hq).symm
        subst q
        exact Or.inr (Or.inl rfl)
      · subst u
        have eq : q=secondBatch (b (f 1)) := (ReadingProblem.Action.request.inj hq).symm
        subst q
        exact Or.inr (Or.inr rfl)
      · subst u; cases hq
  rcases only t ht with e|e|e
  · subst t; cases ha
  · subst t; cases ha
  · subst t
    have out : i=(findFailure lt ([f 0,f 1] ++ (secondBatch (b (f 1))).val.map f)).getD 0 :=
        (ReadingProblem.Action.answer.inj ha).symm
    rw [values] at out
    obtain ⟨j,hj⟩ := findFailure_exists D b bound f
    rw [hj] at out
    have eq : i=j := out
    subst i
    obtain ⟨inside,bad,prior⟩ := findFailure_first f _ j hj
    have all : ∀ k, k < b (f 1)+3 → recorded t2 k (f k) := by
      intro k hk
      rcases k with _|_|k
      · exact ⟨(firstBatch,[f 0,f 1]),by simp [t2],0,rfl,rfl⟩
      · exact ⟨(firstBatch,[f 0,f 1]),by simp [t2],1,rfl,rfl⟩
      · have klt : k<b (f 1)+1 := by omega
        have addr : (secondBatch (b (f 1))).val[k]?=some (k+1+1) := by
          change (List.range' 2 (b (f 1)+1))[k]?=_
          rw [List.getElem?_range' klt]
          congr 1
          omega
        refine ⟨(secondBatch (b (f 1)),(secondBatch (b (f 1))).val.map f),by simp [t2],k,addr,?_⟩
        rw [List.getElem?_map,addr]
        rfl
    exact ⟨⟨bad,prior⟩,all j (by omega),all (j+1) inside⟩

#print axioms findFailure_first
#print axioms first_output

/-- Actual deterministic finite-batch strategy, with precisely two
rounds and a finite search in the gathered prefix. No ordinal
positions need be evaluated by the strategy. -/
theorem correct {lt : Nat → Nat → Prop} [DecidableRel lt]
    (D : OmegaCopy lt) (b : Nat → Nat)
    (bound : ∀ x, x≠D.top → D.position x ≤ b x) :
    (problem lt).Correct (strategy lt b) := by
  intro f
  let t1 : (problem lt).Transcript := [(firstBatch,[f 0,f 1])]
  let t2 : (problem lt).Transcript := [(firstBatch,[f 0,f 1]),
    (secondBatch (b (f 1)),(secondBatch (b (f 1))).val.map f)]
  have h1 : (problem lt).Reachable (strategy lt b) f t1 := .query .initial rfl
  have h2 : (problem lt).Reachable (strategy lt b) f t2 := .query h1 rfl
  have noFurther : ∀ i, strategy lt b t2 ≠ .request i := by intro i e; cases e
  have only : ∀ t, (problem lt).Reachable (strategy lt b) f t →
      t=[] ∨ t=t1 ∨ t=t2 := by
    intro t h
    induction h with
    | initial => exact Or.inl rfl
    | @query t q hr hq ih =>
      rcases ih with e | e | e
      · subst t
        have eq : q=firstBatch := (ReadingProblem.Action.request.inj hq).symm
        subst q
        exact Or.inr (Or.inl rfl)
      · subst t
        have eq : q=secondBatch (b (f 1)) := (ReadingProblem.Action.request.inj hq).symm
        subst q
        exact Or.inr (Or.inr rfl)
      · subst t
        exact False.elim (noFurther q hq)
  constructor
  · exact ⟨t2,_,h2,rfl⟩
  · intro t i ht ha
    rcases only t ht with e | e | e
    · subst t; cases ha
    · subst t; cases ha
    · subst t
      have out : i=(findFailure lt ([f 0,f 1] ++ (secondBatch (b (f 1))).val.map f)).getD 0 :=
        (ReadingProblem.Action.answer.inj ha).symm
      subst i
      rw [values]
      exact findFailure_correct D b bound f

#print axioms values
#print axioms lookup_values
#print axioms findFailure_correct
#print axioms correct

theorem request_short (lt : Nat → Nat → Prop) [DecidableRel lt]
    (b : Nat → Nat) (t : (problem lt).Transcript) {q : Batch}
    (h : strategy lt b t = .request q) : t.length < 2 := by
  cases t with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons a' rest =>
      simp [strategy] at h

/-- The actual two-round strategy has rank at most two under any
ordinal rank interpretation satisfying the exact child-cut equation.
No assumption of correctness is needed for this depth bound; the
previous theorem separately establishes correctness from the bound. -/
theorem rank_upper {Rank : Type finiteRank}
    (lt : Nat → Nat → Prop) [DecidableRel lt] (b : Nat → Nat)
    (le : Rank → Rank → Prop) (succ : Rank → Rank) (zero : Rank)
    (rank : (problem lt).Transcript → Rank)
    (R : Capability.Calibration.RankRecursion ((problem lt).step (strategy lt b)) le succ rank)
    (mono : ∀ a b, le a b → le (succ a) (succ b)) :
    le (rank []) (succ (succ zero)) := by
  apply (R.exact [] _).mpr
  intro u hu
  obtain ⟨f,q,hr,hq,rfl⟩ := hu
  apply mono
  apply (R.exact _ _).mpr
  intro v hv
  obtain ⟨o,q',hr',hq',rfl⟩ := hv
  apply mono
  apply (R.exact _ _).mpr
  intro w hw
  obtain ⟨o',q'',hr'',hq'',eq⟩ := hw
  have e := request_short lt b _ hq''
  simp at e

#print axioms request_short
#print axioms rank_upper

#print axioms fail_within
end OrdinalAnalysis.FinitePosition
