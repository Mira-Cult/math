import OrdinalAnalysis.ReadingAdversary

set_option autoImplicit false
namespace OrdinalAnalysis.SingleAdversary
open ReadingAdversary

/-- A finite table of sampled addresses, represented by its support
list and a total bookkeeping map. The actual oracle uses row values
at those addresses. -/
structure Samples (gap : Nat) where
  keys : List Nat
  coordinate : Nat → Nat
  low : ∀ x ∈ keys, gap ≤ coordinate x
  decreasing : ∀ x ∈ keys, ∀ y ∈ keys, x<y → coordinate y+gap ≤ coordinate x

def Samples.tighten {a b : Nat} (S : Samples a) (h : b≤a) : Samples b :=
  ⟨S.keys,S.coordinate,fun _ hx => Nat.le_trans h (S.low _ hx),
    fun x hx y hy xy => by have q := S.decreasing x hx y hy xy; omega⟩

def rightCoordinates {gap : Nat} (S : Samples gap) (x : Nat) : List Nat :=
  ((S.keys.filter (fun y => decide (x<y))).map S.coordinate)

theorem rightCoordinates_member {gap : Nat} (S : Samples gap) (x y : Nat)
    (hy : y∈S.keys) (h : x<y) : S.coordinate y∈rightCoordinates S x := by
  apply List.mem_map.mpr
  exact ⟨y,List.mem_filter.mpr ⟨hy,by simpa using h⟩,rfl⟩

/-- Insert one new query while halving all required gaps. The chosen
coordinate sits one new gap above the largest right-hand sample. -/
theorem Samples.insert {m : Nat} (S : Samples (m+m)) (x : Nat) :
    ∃ T : Samples m,
      (∀ y, y∈S.keys → y∈T.keys ∧ T.coordinate y=S.coordinate y) ∧
      x∈T.keys ∧ (∀ y, y∈T.keys → y=x ∨ y∈S.keys) := by
  classical
  by_cases hx : x∈S.keys
  · exact ⟨S.tighten (by omega),fun y hy => ⟨hy,rfl⟩,hx,fun y hy => Or.inr hy⟩
  let right := rightCoordinates S x
  let z := right.max?.getD 0
  have maxRight : ∀ y∈S.keys, x<y → S.coordinate y≤z :=
    fun y hy hxy => List.le_max?_getD_of_mem (rightCoordinates_member S x y hy hxy)
  have minLeft : ∀ y∈S.keys, y<x → z+(m+m)≤S.coordinate y := by
    intro y hy hyx
    cases k : right.max? with
    | none => simpa [z,k] using S.low y hy
    | some v =>
      have mem := List.max?_mem k
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp mem
      have a := List.mem_filter.mp hw
      have lt : x<w := by simpa using a.2
      have d := S.decreasing y hy w a.1 (by omega)
      simpa [z,k,←eq] using d
  let coordinate := fun y => if y=x then z+m else S.coordinate y
  have old : ∀ y∈S.keys, coordinate y=S.coordinate y := by
    intro y hy
    have ne : y≠x := by intro e; exact hx (e ▸ hy)
    simp [coordinate,ne]
  let T : Samples m := ⟨x::S.keys,coordinate,by
      intro y hy
      rcases List.mem_cons.mp hy with e | e
      · subst y; simp [coordinate]
      · rw [old y e]; have a := S.low y e; omega,
    by
      intro y hy w hw yw
      rcases List.mem_cons.mp hy with eyi|hy
      · subst y
        rcases List.mem_cons.mp hw with ewi|hw
        · subst w; omega
        · rw [old w hw]
          simp [coordinate]
          have a := maxRight w hw yw
          omega
      · rcases List.mem_cons.mp hw with ewi|hw
        · subst w
          rw [old y hy]
          simp [coordinate]
          have a := minLeft y hy yw
          omega
        · rw [old y hy,old w hw]
          have a := S.decreasing y hy w hw yw
          omega⟩
  exact ⟨T,fun y hy=>⟨List.mem_cons_of_mem _ hy,old y hy⟩,by simp [T],
    fun y hy => List.mem_cons.mp hy⟩

/-- Single-position requests are a restriction of the actual
nonempty-batch problem, not a new oracle task. -/
def Single {lt : Nat → Nat → Prop} (S : (batchProblem lt).Strategy) : Prop :=
  ∀ t q, S t=.request q → ∃ i, q.val=[i]

def known {lt : Nat → Nat → Prop} {m : Nat} (p : Prefix lt) (A : Samples m) (i : Nat) : Prop :=
  i<p.length ∨ i∈A.keys

def sampleOracle {lt : Nat → Nat → Prop} {m : Nat}
    (p : Prefix lt) (row : Nat→Nat) (A : Samples m) (i : Nat) : Nat :=
  if i<p.length then p.value i else row (A.coordinate i)

def supported {lt : Nat → Nat → Prop} {m : Nat} (p : Prefix lt) (A : Samples m)
    (t : (batchProblem lt).Transcript) : Prop :=
  ∀ qr∈t, ∀ i∈(show Batch from qr.1).val, known p A i

theorem replayKnown {lt : Nat → Nat → Prop} {m : Nat} {p : Prefix lt}
    {A : Samples m} {t : (batchProblem lt).Transcript} {f g : Nat→Nat}
    {S : (batchProblem lt).Strategy} (h : (batchProblem lt).Reachable S f t)
    (hs : supported p A t) (agree : ∀ i, known p A i → f i=g i) :
    (batchProblem lt).Reachable S g t := by
  apply replay h
  intro qr hm
  rw [reachable_receipts h qr hm]
  apply List.map_congr_left
  intro i hi
  exact agree i (hs qr hm i hi)

/-- With positive spacing, the proposed answer can always be refuted
without altering any recorded cells. -/
theorem refute {lt : Nat → Nat → Prop} {m : Nat} (hm : 0<m)
    (p : Prefix lt) (row : Nat→Nat) (A : Samples m)
    (inc : ∀ i j, i<j → lt (row i) (row j))
    (below : ∀ i j, i<p.length → lt (row j) (p.value i))
    (i : Nat) :
    ∃ g : Nat→Nat, (∀ j, known p A j → sampleOracle p row A j=g j) ∧
      lt (g (i+1)) (g i) := by
  classical
  have both : known p A i → known p A (i+1) →
      lt (sampleOracle p row A (i+1)) (sampleOracle p row A i) := by
    intro hl hr
    by_cases hright : i+1<p.length
    · have hleft : i<p.length := by omega
      simpa [sampleOracle,hright,hleft] using p.descending i hright
    · by_cases hleft : i<p.length
      · simpa [sampleOracle,hright,hleft] using below i (A.coordinate (i+1)) hleft
      · have d := A.decreasing i (hl.resolve_left hleft) (i+1) (hr.resolve_left hright) (by omega)
        simpa [sampleOracle,hleft,hright] using inc (A.coordinate (i+1)) (A.coordinate i) (by omega)
  by_cases hl : known p A i
  · by_cases hr : known p A (i+1)
    · exact ⟨sampleOracle p row A,fun _ _ => rfl,both hl hr⟩
    · let g := fun j => if j=i+1 then row 0 else sampleOracle p row A j
      have agree : ∀ j, known p A j → sampleOracle p row A j=g j := by
        intro j hj
        have ne : j≠i+1 := by intro e; exact hr (e ▸ hj)
        simp [g,ne]
      refine ⟨g,agree,?_⟩
      simp [g]
      by_cases hp : i<p.length
      · simpa [sampleOracle,hp] using below i 0 hp
      · have lo := A.low i (hl.resolve_left hp)
        simpa [sampleOracle,hp] using inc 0 (A.coordinate i) (by omega)
  · by_cases hr : known p A (i+1)
    · have hp : ¬i+1<p.length := by intro h; exact hl (Or.inl (by omega))
      have hleft : ¬i<p.length := fun h => hl (Or.inl h)
      let g := fun j => if j=i then row (A.coordinate (i+1)+1) else sampleOracle p row A j
      have agree : ∀ j, known p A j → sampleOracle p row A j=g j := by
        intro j hj
        have ne : j≠i := by intro e; exact hl (e ▸ hj)
        simp [g,ne]
      refine ⟨g,agree,?_⟩
      have ne : i+1≠i := by omega
      simpa [g,ne,sampleOracle,hp] using inc (A.coordinate (i+1)) (A.coordinate (i+1)+1) (by omega)
    · let g := fun j => if j=i then row 1 else if j=i+1 then row 0 else sampleOracle p row A j
      have agree : ∀ j, known p A j → sampleOracle p row A j=g j := by
        intro j hj
        have ne₀ : j≠i := by intro e; exact hl (e ▸ hj)
        have ne₁ : j≠i+1 := by intro e; exact hr (e ▸ hj)
        simp [g,ne₀,ne₁]
      refine ⟨g,agree,?_⟩
      have ne : i+1≠i := by omega
      simpa [g,ne] using inc 0 1 (by decide)

/-- The real strategy must request if the adversary still has a
positive-spaced partial oracle. -/
theorem must_request {lt : Nat → Nat → Prop} {m : Nat} (hm : 0<m)
    (p : Prefix lt) (row : Nat→Nat) (A : Samples m)
    (inc : ∀ i j, i<j → lt (row i) (row j))
    (below : ∀ i j, i<p.length → lt (row j) (p.value i))
    (S : (batchProblem lt).Strategy) (H : (batchProblem lt).Correct S)
    (t : (batchProblem lt).Transcript)
    (hr : (batchProblem lt).Reachable S (sampleOracle p row A) t)
    (hs : supported p A t) : ∃ q, S t=.request q := by
  cases h : S t with
  | request q => exact ⟨q,rfl⟩
  | answer i =>
    obtain ⟨g,agree,bad⟩ := refute hm p row A inc below i
    have hr' := replayKnown hr hs agree
    exact False.elim ((H g).2 t i hr' h bad)

def Depth {lt : Nat → Nat → Prop} (S : (batchProblem lt).Strategy)
    (t : (batchProblem lt).Transcript) : Nat → Prop
  | 0 => True
  | k+1 => ∃ u, (batchProblem lt).step S u t ∧ Depth S u k

/-- The gap adversary forces every prescribed finite number of
single-position queries, from any supported committed prefix. -/
theorem force_depth {lt : Nat → Nat → Prop}
    (p : Prefix lt) (row : Nat→Nat)
    (inc : ∀ i j, i<j → lt (row i) (row j))
    (below : ∀ i j, i<p.length → lt (row j) (p.value i))
    (S : (batchProblem lt).Strategy) (H : (batchProblem lt).Correct S)
    (single : Single S) :
    ∀ k (A : Samples (2^k)) (t : (batchProblem lt).Transcript),
      (batchProblem lt).Reachable S (sampleOracle p row A) t →
      supported p A t → Depth S t k := by
  intro k
  induction k with
  | zero => intro _ _ _ _; trivial
  | succ k ih =>
    intro A t hr hs
    obtain ⟨q,hq⟩ := must_request (by exact Nat.two_pow_pos _) p row A inc below S H t hr hs
    obtain ⟨i,qone⟩ := single t q hq
    have split : 2^(k+1)=2^k+2^k := by rw [Nat.pow_succ,Nat.mul_two]
    let B : Samples (2^k+2^k) := ⟨A.keys,A.coordinate,
      fun y hy => by simpa only [← split] using A.low y hy,
      fun y hy z hz e => by simpa only [← split] using A.decreasing y hy z hz e⟩
    have Bkeys : B.keys=A.keys := rfl
    have Bcoord : B.coordinate=A.coordinate := rfl
    obtain ⟨C,old,ci,only⟩ := B.insert i
    have support : ∀ j, known p A j → known p C j := by
      intro j hj
      rcases hj with h | h
      · exact Or.inl h
      · exact Or.inr (old j (by simpa only [Bkeys] using h)).1
    have agree : ∀ j, known p A j → sampleOracle p row A j=sampleOracle p row C j := by
      intro j hj
      rcases hj with hp | hk
      · simp [sampleOracle,hp]
      · have equal := (old j (by simpa only [Bkeys] using hk)).2
        rw [Bcoord] at equal
        simp [sampleOracle,equal]
    have reached := replayKnown hr hs agree
    let u := t++[(q,(batchProblem lt).respond (sampleOracle p row C) q)]
    have step : (batchProblem lt).step S u t := ⟨sampleOracle p row C,q,reached,hq,rfl⟩
    have reachU : (batchProblem lt).Reachable S (sampleOracle p row C) u := .query reached hq
    have supportU : supported p C u := by
      intro qr hqr j hj
      rcases List.mem_append.mp hqr with h | h
      · exact support j (hs qr h j hj)
      · simp at h
        subst qr
        rw [qone] at hj
        have e : j=i := by simpa using hj
        subst j
        exact Or.inr ci
    exact ⟨u,step,ih C u reachU supportU⟩

/-- Initial sparse set is empty; a descending prefix already covering
all recorded addresses therefore admits a depth bound of every size. -/
theorem unboundedDepth {lt : Nat → Nat → Prop}
    (p : Prefix lt) (row : Nat→Nat)
    (inc : ∀ i j, i<j → lt (row i) (row j))
    (below : ∀ i j, i<p.length → lt (row j) (p.value i))
    (S : (batchProblem lt).Strategy) (H : (batchProblem lt).Correct S)
    (single : Single S) (f : Nat→Nat) (t : (batchProblem lt).Transcript)
    (hf : p.Extends f) (hr : (batchProblem lt).Reachable S f t) (ht : Within p t) :
    ∀ k, Depth S t k := by
  intro k
  let A : Samples (2^k) := ⟨[],fun _ => 0,by simp,by simp⟩
  have hA : p.Extends (sampleOracle p row A) := by intro i hi; simp [sampleOracle,hi]
  have ha := reachable_transfer p S hf hA hr ht
  have hs : supported p A t := fun qr hqr i hi => Or.inl (ht qr hqr i hi)
  exact force_depth p row inc below S H single k A t ha hs

theorem earlier {lt : Nat → Nat → Prop}
    (p : Prefix lt) (tr : ∀ a b c, lt a b → lt b c → lt a c) :
    ∀ j, j<p.length → ∀ i, i<j → lt (p.value j) (p.value i) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj i hij
    have prev : j-1<j := by omega
    have step := p.descending (j-1) (by omega)
    have e : j-1+1=j := by omega
    rw [e] at step
    by_cases last : i=j-1
    · simpa [last] using step
    · exact tr _ _ _ step (ih (j-1) prev (by omega) i (by omega))

theorem below_all {lt : Nat → Nat → Prop}
    (p : Prefix lt) (tr : ∀ a b c, lt a b → lt b c → lt a c)
    (row : Nat→Nat)
    (below : ∀ _h : 0<p.length, ∀ j, lt (row j) (p.value (p.length-1))) :
    ∀ i j, i<p.length → lt (row j) (p.value i) := by
  intro i j hi
  have h := below (by omega) j
  by_cases he : i=p.length-1
  · simpa [he] using h
  · exact tr _ _ _ h (earlier p tr (p.length-1) (by omega) i (by omega))

universe rankU

theorem depth_rank {lt : Nat → Nat → Prop} {S : (batchProblem lt).Strategy}
    {Rank : Type rankU} {le : Rank→Rank→Prop} {succ : Rank→Rank}
    {rank : (batchProblem lt).Transcript→Rank}
    (R : Capability.Calibration.RankRecursion ((batchProblem lt).step S) le succ rank)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    (num : Nat→Rank) (zero : ∀ a, le (num 0) a)
    (stepEq : ∀ k, num (k+1)=succ (num k)) :
    ∀ k t, Depth S t k → le (num k) (rank t) := by
  intro k
  induction k with
  | zero => intro t _; exact zero _
  | succ k ih =>
    intro t h
    obtain ⟨u,hu,deep⟩ := h
    rw [stepEq]
    exact trans _ _ _ (mono _ _ (ih u deep)) ((R.exact t _).mp (refl _) u hu)

/-- Independent block recurrence for every correct single-position
strategy: bottom omega row forces all finite ranks. Higher rows
give the same strict-successor induction as the batch lower bound. -/
theorem block_lower {Block : Type} {Rank : Type rankU}
    {lt : Nat→Nat→Prop} (ltr : ∀ a b c, lt a b → lt b c → lt a c)
    (bLt : Block→Block→Prop) (bw : WellFounded bLt) (top : Block)
    (tr : ∀ a b c, bLt a b → bLt b c → bLt a c)
    (row : Block→Nat→Nat)
    (inc : ∀ b, bLt b top → ∀ i j, i<j → lt (row b i) (row b j))
    (cross : ∀ a b, bLt a b → bLt b top → ∀ i j, lt (row a i) (row b j))
    (S : (batchProblem lt).Strategy) (H : (batchProblem lt).Correct S) (single : Single S)
    (le : Rank→Rank→Prop) (succ : Rank→Rank)
    (rank : (batchProblem lt).Transcript→Rank)
    (R : Capability.Calibration.RankRecursion ((batchProblem lt).step S) le succ rank)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    (num : Nat→Rank) (zero : ∀ a, le (num 0) a)
    (stepEq : ∀ k, num (k+1)=succ (num k))
    (L : Block→Rank)
    (eq : ∀ b, (∃ a, bLt a b) → ∀ upper,
      le (L b) upper ↔ (∀ n, le (num n) upper) ∧
        ∀ a, bLt a b → (∃ c, bLt c a) → le (succ (L a)) upper) :
    ∀ b, (b=top ∨ bLt b top) → (∃ a, bLt a b) →
        ∀ (p : Prefix lt) (f : Nat→Nat) (t : (batchProblem lt).Transcript),
      p.Extends f → (batchProblem lt).Reachable S f t → Within p t →
      (∀ a, bLt a b → ∀ _h : 0<p.length, ∀ i, lt (row a i) (p.value (p.length-1))) →
      le (L b) (rank t) := by
  intro b
  induction b using bw.induction with
  | h b ih =>
    intro btop nz p f t hf ht hw rows
    have bt : ∀ a, bLt a b → bLt a top := by
      intro a hab
      rcases btop with e | e
      · simpa [e] using hab
      · exact tr _ _ _ hab e
    obtain ⟨a0,ha0⟩ := nz
    apply (eq b ⟨a0,ha0⟩ _).mpr
    constructor
    · intro n
      have deep := unboundedDepth p (row a0) (inc a0 (bt a0 ha0))
        (below_all p ltr (row a0) (rows a0 ha0)) S H single f t hf ht hw n
      exact depth_rank R refl trans mono num zero stepEq n t deep
    · intro a hab anz
      have pair : ∃ x y, lt y x := ⟨row a0 1,row a0 0,inc a0 (bt a0 ha0) 0 1 (by decide)⟩
      obtain ⟨q,hq⟩ := ReadingAdversary.must_request p S H pair
        (fun hp => ⟨row a0 0,rows a0 ha0 hp 0⟩) hf ht hw
      obtain ⟨p',positive,old,endAt,u,step,reach,contain⟩ :=
        round_to_row p S (row a) (inc a (bt a hab)) (rows a hab) hf ht hw hq
      have lower := ih a hab (Or.inr (bt a hab)) anz p' p'.value u
        (fun _ _ => rfl) reach contain (by
          intro c hca _ i
          rw [endAt]
          exact cross c a hca (bt a hab) i 0)
      exact trans _ _ _ (mono _ _ lower) ((R.exact t _).mp (refl _) u step)

#print axioms block_lower
#print axioms unboundedDepth
#print axioms Samples.insert
#print axioms refute
end OrdinalAnalysis.SingleAdversary
