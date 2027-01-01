import OrdinalAnalysis.FiniteConflict

/-! Exact finite-prefix timing of a finite conflict family.
A deadline is the number of scanned edges (none means no finite failure).
The dual formula includes empty edges, empty families and labels that
never fail. The executable scan retains just the surviving labels. -/
set_option autoImplicit false
set_option warningAsError true

namespace OrdinalAnalysis.FiniteConflict
universe u

abbrev Deadline := Option Nat

def readyAt (t : Deadline) (n : Nat) : Prop :=
  ∃ k, t = some k ∧ k ≤ n

def deadlineMin : Deadline → Deadline → Deadline
  | none, t => t
  | t, none => t
  | some a, some b => some (min a b)

def deadlineMax : Deadline → Deadline → Deadline
  | none, _ => none
  | _, none => none
  | some a, some b => some (max a b)

theorem ready_min (a b : Deadline) (n : Nat) :
    readyAt (deadlineMin a b) n ↔ readyAt a n ∨ readyAt b n := by
  cases a <;> cases b <;> simp [deadlineMin, readyAt]
  omega

theorem ready_max (a b : Deadline) (n : Nat) :
    readyAt (deadlineMax a b) n ↔ readyAt a n ∧ readyAt b n := by
  cases a <;> cases b <;> simp [deadlineMax, readyAt]
  omega

def minDeadline (ts : List Deadline) : Deadline :=
  ts.foldr deadlineMin none

def maxDeadline (ts : List Deadline) : Deadline :=
  ts.foldr deadlineMax (some 0)

theorem ready_minList (ts : List Deadline) (n : Nat) :
    readyAt (minDeadline ts) n ↔ ∃ t, t ∈ ts ∧ readyAt t n := by
  induction ts with
  | nil => simp [minDeadline,readyAt]
  | cons a ts ih =>
    change readyAt (deadlineMin a (minDeadline ts)) n ↔ _
    rw [ready_min,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h|⟨t,hm,hr⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨t,Or.inr hm,hr⟩
    · rintro ⟨t,ht,hr⟩
      rcases ht with rfl|hm
      · exact Or.inl hr
      · exact Or.inr ⟨t,hm,hr⟩

theorem ready_maxList (ts : List Deadline) (n : Nat) :
    readyAt (maxDeadline ts) n ↔ ∀ t, t ∈ ts → readyAt t n := by
  induction ts with
  | nil => simp [maxDeadline,readyAt]
  | cons a ts ih =>
    change readyAt (deadlineMax a (maxDeadline ts)) n ↔ _
    rw [ready_max,ih]
    simp

def edgeDeadline (τ : Nat → Deadline) (edge : List Nat) : Deadline :=
  maxDeadline (edge.map τ)

def winningDeadline (edges : List (List Nat)) (τ : Nat → Deadline) : Deadline :=
  minDeadline (edges.map (edgeDeadline τ))

def blockingDeadline (edges : List (List Nat)) (τ : Nat → Deadline) : Deadline :=
  maxDeadline ((hittingLists edges).map (fun H => minDeadline (H.map τ)))

def Settled (edges : List (List Nat)) (τ : Nat → Deadline) (n : Nat) : Prop :=
  ∃ edge, edge ∈ edges ∧ ∀ e, e ∈ edge → readyAt (τ e) n

theorem winning_exact (edges : List (List Nat)) (τ : Nat → Deadline) (n : Nat) :
    readyAt (winningDeadline edges τ) n ↔ Settled edges τ n := by
  unfold winningDeadline
  rw [ready_minList]
  constructor
  · rintro ⟨t,ht,h⟩
    obtain ⟨edge,he,eq⟩ := List.mem_map.mp ht
    subst t
    change readyAt (maxDeadline (edge.map τ)) n at h
    rw [ready_maxList] at h
    exact ⟨edge,he,fun e hee => h _ (List.mem_map.mpr ⟨e,hee,rfl⟩)⟩
  · rintro ⟨edge,he,h⟩
    refine ⟨edgeDeadline τ edge,List.mem_map.mpr ⟨edge,he,rfl⟩,?_⟩
    change readyAt (maxDeadline (edge.map τ)) n
    rw [ready_maxList]
    intro t ht
    obtain ⟨e,hee,eq⟩ := List.mem_map.mp ht
    subst t
    exact h e hee

theorem blocking_exact (edges : List (List Nat)) (τ : Nat → Deadline) (n : Nat) :
    readyAt (blockingDeadline edges τ) n ↔
      ∀ H, H ∈ hittingLists edges → ∃ e, e ∈ H ∧ readyAt (τ e) n := by
  unfold blockingDeadline
  rw [ready_maxList]
  constructor
  · intro h H hm
    have hr := h (minDeadline (H.map τ)) (List.mem_map.mpr ⟨H,hm,rfl⟩)
    rw [ready_minList] at hr
    obtain ⟨t,ht,hr⟩ := hr
    obtain ⟨e,he,eq⟩ := List.mem_map.mp ht
    subst t
    exact ⟨e,he,hr⟩
  · intro h t ht
    obtain ⟨H,hm,eq⟩ := List.mem_map.mp ht
    subst t
    rw [ready_minList]
    obtain ⟨e,he,hr⟩ := h H hm
    exact ⟨τ e,List.mem_map.mpr ⟨e,he,rfl⟩,hr⟩

theorem settled_iff_hits (edges : List (List Nat)) (τ : Nat → Deadline) (n : Nat) :
    Settled edges τ n ↔
      ∀ H, H ∈ hittingLists edges → ∃ e, e ∈ H ∧ readyAt (τ e) n := by
  classical
  constructor
  · rintro ⟨edge,hm,h⟩ H hH
    have hit := (hittingExact edges H).mp (List.mem_filter.mp hH).2
    obtain ⟨e,he,hE⟩ := hit edge hm
    exact ⟨e,hE,h e he⟩
  · intro h
    apply Classical.byContradiction
    intro no
    let live : Nat → Bool := fun e => decide (¬ readyAt (τ e) n)
    let H := (roster edges).filter live
    have hit : Hitting edges H := by
      intro edge hm
      apply Classical.byContradiction
      intro miss
      apply no
      refine ⟨edge,hm,?_⟩
      intro e he
      apply Classical.byContradiction
      intro hr
      have re : e ∈ roster edges := List.mem_flatten.mpr ⟨edge,hm,he⟩
      exact miss ⟨e,he,List.mem_filter.mpr ⟨re,by simp [live,hr]⟩⟩
    have hH : H ∈ hittingLists edges :=
      List.mem_filter.mpr ⟨filter_mem_sublists live _,(hittingExact edges H).mpr hit⟩
    obtain ⟨e,he,hr⟩ := h H hH
    exact (of_decide_eq_true (List.mem_filter.mp he).2) hr

theorem deadline_ext {a b : Deadline}
    (h : ∀ n, readyAt a n ↔ readyAt b n) : a = b := by
  cases a <;> cases b
  · rfl
  · rename_i b
    have hb := (h b).mpr ⟨b,rfl,Nat.le_refl b⟩
    simp [readyAt] at hb
  · rename_i a
    have ha := (h a).mp ⟨a,rfl,Nat.le_refl a⟩
    simp [readyAt] at ha
  · rename_i a b
    have hab := (h a).mp ⟨a,rfl,Nat.le_refl a⟩
    have hba := (h b).mpr ⟨b,rfl,Nat.le_refl b⟩
    simp [readyAt] at hab hba
    congr
    omega

/-- min_edge max_label τ = max_hitting-list min_label τ, including infinity. -/
theorem deadline_duality (edges : List (List Nat)) (τ : Nat → Deadline) :
    winningDeadline edges τ = blockingDeadline edges τ := by
  apply deadline_ext
  intro n
  rw [winning_exact,blocking_exact,settled_iff_hits]

/-- Direct executable finite-prefix scan. A label survives exactly while
all tested edges satisfy its relation. Repetitions in the roster are harmless. -/
def liveAfter (edges : List (List Nat)) (test : Nat → Nat → Bool) :
    Nat → List Nat
  | 0 => roster edges
  | n+1 => (liveAfter edges test n).filter (fun e => test e n)

theorem liveAfter_exact (edges : List (List Nat)) (test : Nat → Nat → Bool)
    (n e : Nat) :
    e ∈ liveAfter edges test n ↔ e ∈ roster edges ∧ ∀ i, i<n → test e i = true := by
  induction n with
  | zero => simp [liveAfter]
  | succ n ih =>
    simp only [liveAfter,List.mem_filter,ih]
    constructor
    · rintro ⟨⟨hm,ha⟩,hn⟩
      refine ⟨hm,?_⟩
      intro i hi
      by_cases h : i<n
      · exact ha i h
      · have eq : i=n := by omega
        simpa [eq] using hn
    · rintro ⟨hm,ha⟩
      exact ⟨⟨hm,fun i hi=>ha i (by omega)⟩,ha n (by omega)⟩

def settledCheck (edges : List (List Nat)) (test : Nat → Nat → Bool) (n : Nat) : Bool :=
  !(hittingCheck edges (liveAfter edges test n))

theorem settledCheck_exact (edges : List (List Nat)) (test : Nat → Nat → Bool)
    (n : Nat) :
    settledCheck edges test n = true ↔
      ∃ edge, edge ∈ edges ∧ ∀ e, e ∈ edge → ∃ i, i<n ∧ test e i = false := by
  classical
  have hfalse : settledCheck edges test n = true ↔
      ¬ Hitting edges (liveAfter edges test n) := by
    simp [settledCheck,←hittingExact]
  rw [hfalse]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro edge hm
    apply Classical.byContradiction
    intro miss
    apply no
    refine ⟨edge,hm,?_⟩
    intro e he
    apply Classical.byContradiction
    intro nof
    have all : ∀ i, i<n → test e i=true := by
      intro i hi
      cases h : test e i
      · exact False.elim (nof ⟨i,hi,h⟩)
      · rfl
    exact miss ⟨e,he,(liveAfter_exact _ _ _ _).mpr
      ⟨List.mem_flatten.mpr ⟨edge,hm,he⟩,all⟩⟩
  · rintro ⟨edge,hm,h⟩ hit
    obtain ⟨e,he,hl⟩ := hit edge hm
    obtain ⟨i,hi,hf⟩ := h e he
    exact Bool.noConfusion (hf.symm.trans (((liveAfter_exact _ _ _ _).mp hl).2 i hi))

theorem exactFirstPrefix (edges : List (List Nat)) (test : Nat → Nat → Bool)
    (τ : Nat → Deadline)
    (firstFailure : ∀ e n, readyAt (τ e) n ↔ ∃ i, i<n ∧ test e i=false)
    (n : Nat) :
    settledCheck edges test n = true ↔ readyAt (winningDeadline edges τ) n := by
  rw [settledCheck_exact,winning_exact,Settled]
  simp only [firstFailure]

/-- A finite failure has a first index, without presupposing any
computability or total finite failure bound. -/
theorem leastFailure (f : Nat → Bool) (h : ∃ i, f i=false) :
    ∃ k, f k=false ∧ ∀ i, i<k → f i=true := by
  obtain ⟨n,hn⟩ := h
  have aux : ∀ n, f n=false → ∃ k, f k=false ∧ ∀ i, i<k → f i=true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases ht : ∃ i, i<n ∧ f i=false
      · obtain ⟨i,hi,hf⟩ := ht
        exact ih i hi hf
      · refine ⟨n,hn,?_⟩
        intro i hi
        cases he : f i
        · exact False.elim (ht ⟨i,hi,he⟩)
        · rfl
  exact aux n hn

theorem firstFailureExists (f : Nat → Bool) :
    ∃ t : Deadline, ∀ n, readyAt t n ↔ ∃ i, i<n ∧ f i=false := by
  classical
  by_cases h : ∃ i, f i=false
  · obtain ⟨k,hk,hmin⟩ := leastFailure f h
    refine ⟨some (k+1),?_⟩
    intro n
    constructor
    · rintro ⟨q,hq,hn⟩
      have he : q=k+1 := (Option.some.inj hq).symm
      exact ⟨k,by omega,hk⟩
    · rintro ⟨i,hi,hf⟩
      have hki : k≤i := by
        by_cases hh : i<k
        · exact Bool.noConfusion (hf.symm.trans (hmin i hh))
        · omega
      exact ⟨k+1,rfl,by omega⟩
  · refine ⟨none,?_⟩
    intro n
    constructor
    · rintro ⟨_,he,_⟩
      contradiction
    · rintro ⟨i,_,hi⟩
      exact False.elim (h ⟨i,hi⟩)

/-- This is the actual deadline of a possibly nonterminating stream,
not an executable decision of whether a failure ever occurs. -/
noncomputable def firstFailureDeadline (test : Nat → Nat → Bool) (e : Nat) : Deadline :=
  Classical.choose (firstFailureExists (test e))

theorem firstFailureDeadline_exact (test : Nat → Nat → Bool) (e n : Nat) :
    readyAt (firstFailureDeadline test e) n ↔ ∃ i, i<n ∧ test e i=false :=
  Classical.choose_spec (firstFailureExists (test e)) n

noncomputable def leastPrefix (edges : List (List Nat)) (test : Nat → Nat → Bool) :
    Deadline := winningDeadline edges (firstFailureDeadline test)

theorem leastPrefix_exact (edges : List (List Nat)) (test : Nat → Nat → Bool) (n : Nat) :
    readyAt (leastPrefix edges test) n ↔ settledCheck edges test n=true :=
  (exactFirstPrefix edges test _ (firstFailureDeadline_exact test) n).symm

theorem leastPrefix_minimal (edges : List (List Nat)) (test : Nat → Nat → Bool)
    (n : Nat) :
    leastPrefix edges test = some n →
      settledCheck edges test n=true ∧ ∀ m, m<n → settledCheck edges test m=false := by
  intro h
  refine ⟨(leastPrefix_exact _ _ _).mp ⟨n,h,Nat.le_refl n⟩,?_⟩
  intro m hm
  cases e : settledCheck edges test m
  · rfl
  · obtain ⟨q,hq,hqm⟩ := (leastPrefix_exact _ _ _).mpr e
    rw [h] at hq
    have he := Option.some.inj hq
    omega

theorem leastPrefix_never (edges : List (List Nat)) (test : Nat → Nat → Bool) :
    leastPrefix edges test = none ↔ ∀ n, settledCheck edges test n=false := by
  constructor
  · intro h n
    cases e : settledCheck edges test n
    · rfl
    · obtain ⟨q,hq,_⟩ := (leastPrefix_exact _ _ _).mpr e
      rw [h] at hq
      contradiction
  · intro h
    cases e : leastPrefix edges test with
    | none => rfl
    | some n =>
      have ht := (leastPrefix_exact edges test n).mp ⟨n,e,Nat.le_refl n⟩
      rw [h n] at ht
      contradiction

/-- A single pass over the first n tested transitions. The previous
live roster and earliest settled prefix are reused rather than
recomputing any diagram or hitting-list enumeration. -/
def scanState (edges : List (List Nat)) (test : Nat → Nat → Bool) :
    Nat → List Nat × Deadline
  | 0 => (roster edges, if hittingCheck edges (roster edges) then none else some 0)
  | n+1 =>
    let old := scanState edges test n
    let live := old.1.filter (fun e => test e n)
    (live, match old.2 with
      | some k => some k
      | none => if hittingCheck edges live then none else some (n+1))

theorem scanState_live (edges : List (List Nat)) (test : Nat → Nat → Bool) (n : Nat) :
    (scanState edges test n).1 = liveAfter edges test n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [scanState,liveAfter,ih]

theorem scanState_first (edges : List (List Nat)) (test : Nat → Nat → Bool)
    (n q : Nat) :
    (scanState edges test n).2 = some q ↔
      leastPrefix edges test = some q ∧ q≤n := by
  induction n generalizing q with
  | zero =>
    change (if hittingCheck edges (roster edges) then none else some 0) = some q ↔ _
    cases e : hittingCheck edges (roster edges)
    · have hs : settledCheck edges test 0=true := by simp [settledCheck,liveAfter,e]
      obtain ⟨k,hk,hk0⟩ := (leastPrefix_exact _ _ _).mpr hs
      have eq : k=0 := by omega
      subst k
      simp [hk] <;> omega
    · have hs : settledCheck edges test 0=false := by simp [settledCheck,liveAfter,e]
      simp only [ite_true,reduceCtorEq,false_iff]
      rintro ⟨h,hq⟩
      have hh := (leastPrefix_exact edges test 0).mp ⟨q,h,hq⟩
      rw [hs] at hh
      contradiction
  | succ n ih =>
    change (match (scanState edges test n).2 with
      | some k => some k
      | none => if hittingCheck edges ((scanState edges test n).1.filter (fun e=>test e n))
          then none else some (n+1)) = some q ↔ _
    rw [scanState_live]
    cases old : (scanState edges test n).2 with
    | some k =>
      obtain ⟨hk,hkn⟩ := (ih k).mp old
      simp [hk]
      omega
    | none =>
      have noEarly : ∀ j, leastPrefix edges test=some j → n<j := by
        intro j he
        by_cases hj : j≤n
        · have hh := (ih j).mpr ⟨he,hj⟩
          rw [old] at hh
          contradiction
        · omega
      change (if hittingCheck edges (liveAfter edges test (n+1)) then none else some (n+1)) = some q ↔ _
      cases e : hittingCheck edges (liveAfter edges test (n+1))
      · have hs : settledCheck edges test (n+1)=true := by simp [settledCheck,e]
        obtain ⟨k,hk,hkn⟩ := (leastPrefix_exact _ _ _).mpr hs
        have eq : k=n+1 := by have := noEarly k hk; omega
        subst k
        simp [hk] <;> omega
      · have hs : settledCheck edges test (n+1)=false := by simp [settledCheck,e]
        simp only [ite_true,reduceCtorEq,false_iff]
        rintro ⟨h,hq⟩
        have hh := (leastPrefix_exact edges test (n+1)).mp ⟨q,h,hq⟩
        rw [hs] at hh
        contradiction


/-- An actual generic least-prefix cost capability. This is about the
counted stream transitions only, not the size of proof receipts. -/
theorem leastPrefixCapability {Stage : Type u} (edges : Stage → List (List Nat))
    (test : Stage → Nat → Nat → Bool) :
    Capability.Resource.LeastWitnessCost
      (fun h n => settledCheck (edges h) (test h) n=true)
      (fun _ n => n) (fun h => leastPrefix (edges h) (test h)) := by
  constructor
  · intro h m
    constructor
    · intro he
      obtain ⟨hs,hmin⟩ := leastPrefix_minimal _ _ _ he
      refine ⟨⟨m,hs,rfl⟩,?_⟩
      intro c hc
      by_cases ht : c<m
      · rw [hmin c ht] at hc
        contradiction
      · omega
    · rintro ⟨⟨c,hc,eq⟩,hmin⟩
      subst c
      obtain ⟨q,hq,hqm⟩ := (leastPrefix_exact _ _ _).mpr hc
      have hs := (leastPrefix_minimal _ _ _ hq).1
      have hm := hmin q hs
      have he : q=m := by omega
      simpa [he] using hq
  · intro h
    rw [leastPrefix_never]
    constructor
    · rintro no ⟨n,hn⟩
      rw [no n] at hn
      contradiction
    · intro no n
      cases he : settledCheck (edges h) (test h) n
      · rfl
      · exact False.elim (no ⟨n,he⟩)

end OrdinalAnalysis.FiniteConflict

#print axioms OrdinalAnalysis.FiniteConflict.deadline_duality
#print axioms OrdinalAnalysis.FiniteConflict.liveAfter_exact
#print axioms OrdinalAnalysis.FiniteConflict.exactFirstPrefix
#print axioms OrdinalAnalysis.FiniteConflict.leastPrefix_minimal
#print axioms OrdinalAnalysis.FiniteConflict.leastPrefix_never
#print axioms OrdinalAnalysis.FiniteConflict.scanState_first

#print axioms OrdinalAnalysis.FiniteConflict.leastPrefixCapability
