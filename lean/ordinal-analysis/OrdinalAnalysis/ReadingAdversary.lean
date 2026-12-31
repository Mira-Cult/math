import OrdinalAnalysis.Strategies
set_option autoImplicit false
universe advRank
namespace OrdinalAnalysis.ReadingAdversary

abbrev Batch := {q : List Nat // q ≠ []}

def batchProblem (lt : Nat → Nat → Prop) : ReadingProblem where
  Oracle := Nat → Nat
  Request := Batch
  Reply := List Nat
  Answer := Nat
  respond := fun f q => q.val.map f
  correct := fun f i => ¬ lt (f (i+1)) (f i)

structure Prefix (lt : Nat → Nat → Prop) where
  length : Nat
  value : Nat → Nat
  descending : ∀ i, i + 1 < length → lt (value (i+1)) (value i)

def Prefix.Extends {lt : Nat → Nat → Prop} (p : Prefix lt) (f : Nat → Nat) : Prop :=
  ∀ i, i < p.length → f i = p.value i

/-- A committed descending prefix whose last entry still has a
predecessor cannot certify even one proposed failed edge. We need only
make the single output edge descend, not extend the entire prefix to
an impossible infinite descent. -/
theorem Prefix.refute {lt : Nat → Nat → Prop} (p : Prefix lt)
    (pair : ∃ a b, lt b a)
    (available : ∀ _h : 0 < p.length, ∃ y, lt y (p.value (p.length - 1)))
    (i : Nat) : ∃ f, p.Extends f ∧ lt (f (i+1)) (f i) := by
  by_cases h : i + 1 < p.length
  · exact ⟨p.value, fun _ _ => rfl, p.descending i h⟩
  by_cases hi : i < p.length
  · have e : i + 1 = p.length := by omega
    obtain ⟨y, hy⟩ := available (by omega)
    let f := fun j => if j < p.length then p.value j else y
    refine ⟨f, fun j hj => by simp [f,hj], ?_⟩
    have hj : ¬ i+1 < p.length := by omega
    simp [f,hi,hj]
    have ei : i = p.length - 1 := by omega
    rw [ei]
    exact hy
  · obtain ⟨a,b,hab⟩ := pair
    let f := fun j => if j < p.length then p.value j else if j = i then a else b
    refine ⟨f, fun j hj => by simp [f,hj], ?_⟩
    have hj : ¬ i+1 < p.length := by omega
    have hn : i+1 ≠ i := by omega
    simpa [f,hi,hj,hn] using hab

def Within {lt : Nat → Nat → Prop} (p : Prefix lt)
    (t : (batchProblem lt).Transcript) : Prop :=
  ∀ qr ∈ t, ∀ i ∈ ((show Batch from qr.1).val), i < p.length

theorem reachable_transfer {lt : Nat → Nat → Prop} (p : Prefix lt)
    (S : (batchProblem lt).Strategy) {f f' : Nat → Nat}
    (hf : p.Extends f) (hf' : p.Extends f')
    {t : (batchProblem lt).Transcript}
    (h : (batchProblem lt).Reachable S f t) (ht : Within p t) :
    (batchProblem lt).Reachable S f' t := by
  induction h with
  | initial => exact .initial
  | @query t q h hq ih =>
    have ht0 : Within p t := by
      intro qr hm
      apply ht qr
      exact List.mem_append_left _ hm
    have he : (batchProblem lt).respond f q = (batchProblem lt).respond f' q := by
      change (show Batch from q).val.map f = (show Batch from q).val.map f'
      apply List.map_congr_left
      intro i hi
      have hip : i < p.length := ht (q,(batchProblem lt).respond f q) (by simp) i hi
      exact (hf i hip).trans (hf' i hip).symm
    rw [he]
    exact .query (ih ht0) hq

/-- No correct batch strategy can stop at a transcript consistent
with a committed descending prefix ending above the bottom. This
works for arbitrary outputs, even if the asserted edge was not read. -/
theorem cannot_answer {lt : Nat → Nat → Prop} (p : Prefix lt)
    (S : (batchProblem lt).Strategy) (correct : (batchProblem lt).Correct S)
    (pair : ∃ a b, lt b a)
    (available : ∀ _h : 0 < p.length, ∃ y, lt y (p.value (p.length - 1)))
    {f : Nat → Nat} (hf : p.Extends f)
    {t : (batchProblem lt).Transcript} (h : (batchProblem lt).Reachable S f t)
    (ht : Within p t) (i : Nat) : S t ≠ .answer i := by
  intro ans
  obtain ⟨f', hf', bad⟩ := p.refute pair available i
  have reach := reachable_transfer p S hf hf' h ht
  exact ((correct f').2 t i reach ans) bad

/-- One round adds exactly one pair to the transcript. -/
theorem step_length {lt : Nat → Nat → Prop} {S : (batchProblem lt).Strategy}
    {t u : (batchProblem lt).Transcript} (h : (batchProblem lt).step S u t) :
    u.length = t.length + 1 := by
  obtain ⟨o,q,ht,hq,rfl⟩ := h
  simp

theorem reachable_answer_terminal {P : ReadingProblem} {S : P.Strategy}
    {t u : P.Transcript} {i : P.Answer}
    (a : S t = .answer i) : ¬ P.step S u t := by
  rintro ⟨o,q,ht,hq,he⟩
  rw [a] at hq
  cases hq

/-- Every reachable prefix of a conversation ending in an answer is
a prefix of that unique conversation; oracle consistency is built
into Reachable. -/
theorem reachable_same_length {P : ReadingProblem} {S : P.Strategy}
    {f : P.Oracle} {t u : P.Transcript}
    (ht : P.Reachable S f t) (hu : P.Reachable S f u)
    (h : t.length = u.length) : t = u := by
  induction ht generalizing u with
  | initial =>
    cases u with
    | nil => rfl
    | cons _ _ => simp at h
  | @query t q ht hq ih =>
    cases hu with
    | initial => simp at h
    | @query u r hu hr =>
      have huLen : t.length = u.length := by simpa using h
      have e := ih hu huLen
      subst u
      rw [hq] at hr
      cases hr
      rfl

#print axioms step_length
#print axioms reachable_answer_terminal
#print axioms reachable_same_length

/-- Extension of a finite committed prefix, retaining each old answer. -/
def Prefix.InitialSegment {lt : Nat → Nat → Prop} (p q : Prefix lt) : Prop :=
  p.length ≤ q.length ∧ ∀ i, i < p.length → p.value i = q.value i

theorem Prefix.extend_value {lt : Nat → Nat → Prop} {p q : Prefix lt}
    (h : p.InitialSegment q) : p.Extends q.value := fun i hi => (h.2 i hi).symm

theorem within_mono {lt : Nat → Nat → Prop} {p q : Prefix lt}
    (h : p.InitialSegment q) {t : (batchProblem lt).Transcript}
    (ht : Within p t) : Within q t := by
  intro qr hm i hi
  exact Nat.lt_of_lt_of_le (ht qr hm i hi) h.1

theorem must_request {lt : Nat → Nat → Prop} (p : Prefix lt)
    (S : (batchProblem lt).Strategy) (correct : (batchProblem lt).Correct S)
    (pair : ∃ a b, lt b a)
    (available : ∀ _h : 0 < p.length, ∃ y, lt y (p.value (p.length - 1)))
    {f : Nat → Nat} (hf : p.Extends f)
    {t : (batchProblem lt).Transcript} (h : (batchProblem lt).Reachable S f t)
    (ht : Within p t) : ∃ q : Batch, S t = .request q := by
  cases e : S t with
  | request q => exact ⟨q,rfl⟩
  | answer i => exact False.elim ((cannot_answer p S correct pair available hf h ht i) e)

/-- Extend a committed prefix past the next batch. The new transcript
is an actual child in the very same oracle strategy tree, not a
synthetic or independent-choice dialogue. -/
theorem extend_round {lt : Nat → Nat → Prop}
    {p p' : Prefix lt} (hp : p.InitialSegment p')
    (S : (batchProblem lt).Strategy)
    {f : Nat → Nat} (hf : p.Extends f)
    {t : (batchProblem lt).Transcript} (h : (batchProblem lt).Reachable S f t)
    (ht : Within p t) {q : Batch} (hq : S t = .request q)
    (covered : ∀ i ∈ q.val, i < p'.length) :
    let u : (batchProblem lt).Transcript := List.append (show List (Batch × List Nat) from t) [(q, q.val.map p'.value)]
    (batchProblem lt).step S u t ∧
    (batchProblem lt).Reachable S p'.value u ∧ Within p' u := by
  have hr := reachable_transfer p S hf (Prefix.extend_value hp) h ht
  refine ⟨⟨p'.value,q,hr,hq,rfl⟩,.query hr hq,?_⟩
  intro qr hm i hi
  rcases List.mem_append.mp hm with hm | hm
  · exact within_mono hp ht qr hm i hi
  · simp at hm
    subst qr
    exact covered i hi

#print axioms must_request
#print axioms extend_round

/-- The adversary can force two rounds whenever arbitrarily long
finite descending prefixes ending above a smaller point exist.
This is the base ordinal lower bound in the batch theorem. -/
theorem force_two_rounds {lt : Nat → Nat → Prop}
    (S : (batchProblem lt).Strategy)
    (correct : (batchProblem lt).Correct S)
    (long : ∀ N : Nat, ∃ p : Prefix lt, N ≤ p.length ∧
      ∃ y, lt y (p.value (p.length-1))) :
    ∃ t u : (batchProblem lt).Transcript,
      (batchProblem lt).step S t [] ∧ (batchProblem lt).step S u t := by
  obtain ⟨p0, h0, y, hy⟩ := long 1
  have pair : ∃ a b, lt b a := ⟨p0.value (p0.length-1),y,hy⟩
  let empty : Prefix lt := ⟨0,fun _ => 0,by simp⟩
  have he : empty.Extends p0.value := by intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  have hw : Within empty [] := by simp [Within]
  obtain ⟨q,hq⟩ := must_request empty S correct pair (by intro h; exact False.elim (Nat.not_lt_zero 0 h)) he .initial hw
  obtain ⟨p,hp,y',hy'⟩ := long (q.val.foldl max 0 + 1)
  have hs : empty.InitialSegment p := by
    constructor
    · exact Nat.zero_le _
    · intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  have cover : ∀ i ∈ q.val, i < p.length := by
    intro i hi
    have hmax : ∀ (l : List Nat) (m : Nat), ∀ j ∈ l, j ≤ l.foldl max m := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro m j hj
        simp only [List.foldl_cons,List.mem_cons] at hj ⊢
        rcases hj with rfl | hj
        · have acc : ∀ (l : List Nat) (m : Nat), m ≤ l.foldl max m := by
            intro l
            induction l with
            | nil => simp
            | cons a l ih => intro m; exact Nat.le_trans (Nat.le_max_left m a) (ih _)
          exact Nat.le_trans (Nat.le_max_right m j) (acc l _)
        · exact ih _ _ hj
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (hmax _ _ _ hi)) hp
  obtain ⟨hst,hrt,hwt⟩ := extend_round hs S he .initial hw hq cover
  obtain ⟨q',hq'⟩ := must_request p S correct pair (fun _ => ⟨y',hy'⟩)
    (fun _ _ => rfl) hrt hwt
  exact ⟨_,_,hst,⟨p.value,q',hrt,hq',rfl⟩⟩

#print axioms force_two_rounds

/-- Reachability ensures each recorded batch is an actual answer
of that same total oracle. -/
theorem reachable_receipts {lt : Nat → Nat → Prop}
    {S : (batchProblem lt).Strategy} {f : Nat → Nat}
    {t : (batchProblem lt).Transcript} (h : (batchProblem lt).Reachable S f t) :
    ∀ qr ∈ t, (show List Nat from qr.2) = (show Batch from qr.1).val.map f := by
  induction h with
  | initial => simp
  | @query t q ht hq ih =>
    intro qr hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ih qr hm
    · simp at hm
      subst qr
      rfl

theorem replay {lt : Nat → Nat → Prop}
    {S : (batchProblem lt).Strategy} {f f' : Nat → Nat}
    {t : (batchProblem lt).Transcript} (h : (batchProblem lt).Reachable S f t)
    (e : ∀ qr ∈ t, (show List Nat from qr.2) = (show Batch from qr.1).val.map f') :
    (batchProblem lt).Reachable S f' t := by
  induction h with
  | initial => exact .initial
  | @query t q ht hq ih =>
    have e0 : ∀ qr ∈ t, (show List Nat from qr.2) = (show Batch from qr.1).val.map f' :=
      fun qr hm => e qr (List.mem_append_left _ hm)
    have e1 := e (q,(batchProblem lt).respond f q) (by simp)
    change (batchProblem lt).respond f q = (batchProblem lt).respond f' q at e1
    rw [e1]
    exact .query (ih e0) hq

theorem child_contains {lt : Nat → Nat → Prop}
    {S : (batchProblem lt).Strategy} {t u : (batchProblem lt).Transcript}
    (h : (batchProblem lt).step S u t) :
    ∀ qr ∈ t, qr ∈ u := by
  obtain ⟨o,q,hr,hq,rfl⟩ := h
  exact fun qr hm => List.mem_append_left _ hm


#print axioms reachable_receipts
#print axioms replay
#print axioms child_contains

theorem reachable_length_bound {P : ReadingProblem} {S : P.Strategy}
    {f : P.Oracle} {t u : P.Transcript} {i : P.Answer}
    (ht : P.Reachable S f t) (a : S t = .answer i)
    (hu : P.Reachable S f u) : u.length ≤ t.length := by
  induction hu with
  | initial => exact Nat.zero_le _
  | @query u r hu hq ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
    apply Classical.byContradiction
    intro hn
    have e : u.length = t.length := by omega
    have huEq := reachable_same_length hu ht e
    rw [huEq,a] at hq
    cases hq

/-- An infinite chain of actual batch transcripts determines one total
oracle agreeing with every recorded batch. This is precisely the
compactness property of the unrestricted oracle space. -/
theorem chain_has_oracle {lt : Nat → Nat → Prop}
    {S : (batchProblem lt).Strategy}
    (c : Nat → (batchProblem lt).Transcript)
    (h : ∀ n, (batchProblem lt).step S (c (n+1)) (c n)) :
    ∃ f : Nat → Nat, ∀ n, (batchProblem lt).Reachable S f (c n) := by
  classical
  have hex : ∀ n, ∃ f : Nat → Nat, (batchProblem lt).Reachable S f (c n) := by
    intro n
    obtain ⟨f,q,hr,hq,he⟩ := h n
    exact ⟨f,hr⟩
  let fs := fun n => Classical.choose (hex n)
  have hrs : ∀ n, (batchProblem lt).Reachable S (fs n) (c n) :=
    fun n => Classical.choose_spec (hex n)
  have sub : ∀ n m, n ≤ m → ∀ qr ∈ c n, qr ∈ c m := by
    intro n m
    induction m with
    | zero =>
      intro hle qr hm
      have e : n=0 := by omega
      simpa [e] using hm
    | succ m ih =>
      intro hle qr hm
      by_cases e : n=m+1
      · simpa [e] using hm
      · exact child_contains (h m) qr (ih (by omega) qr hm)
  let Seen := fun i : Nat => ∃ n, ∃ qr ∈ c n, i ∈ (show Batch from qr.1).val
  let f := fun i => if e : Seen i then fs (Classical.choose e) i else 0
  have match_cell : ∀ n qr, qr ∈ c n → ∀ i ∈ (show Batch from qr.1).val, fs n i = f i := by
    intro n qr hm i hi
    have se : Seen i := ⟨n,qr,hm,hi⟩
    let j := Classical.choose se
    obtain ⟨qr',hm',hi'⟩ := Classical.choose_spec se
    let k := max n j
    have r1 := reachable_receipts (hrs n) qr hm
    have r2 := reachable_receipts (hrs k) qr (sub n k (Nat.le_max_left _ _) qr hm)
    have e1 := List.map_inj_left.mp (r1.symm.trans r2) i hi
    have r3 := reachable_receipts (hrs j) qr' hm'
    have r4 := reachable_receipts (hrs k) qr' (sub j k (Nat.le_max_right _ _) qr' hm')
    have e2 := List.map_inj_left.mp (r3.symm.trans r4) i hi'
    simp only [f,dite_eq_left se]
    exact e1.trans e2.symm
  refine ⟨f,?_⟩
  intro n
  apply replay (hrs n)
  intro qr hm
  rw [reachable_receipts (hrs n) qr hm]
  exact List.map_congr_left (match_cell n qr hm)

/-- Correctness for all total numerical oracles entails genuine
well-foundedness of the actual batch transcript tree. -/
theorem correct_wf {lt : Nat → Nat → Prop} {S : (batchProblem lt).Strategy}
    (H : (batchProblem lt).Correct S) : WellFounded ((batchProblem lt).step S) := by
  classical
  constructor
  intro root
  apply Classical.byContradiction
  intro bad
  have chooseChild : ∀ t : (batchProblem lt).Transcript,
      ¬ Acc ((batchProblem lt).step S) t →
      ∃ u, (batchProblem lt).step S u t ∧ ¬ Acc ((batchProblem lt).step S) u := by
    intro t ht
    apply Classical.byContradiction
    intro hn
    apply ht
    constructor
    intro u hu
    apply Classical.byContradiction
    intro hnu
    exact hn ⟨u,hu,hnu⟩
  let seq : Nat → {t : (batchProblem lt).Transcript // ¬ Acc ((batchProblem lt).step S) t} :=
    Nat.rec ⟨root,bad⟩ (fun _ t =>
      ⟨Classical.choose (chooseChild t.val t.property),
       (Classical.choose_spec (chooseChild t.val t.property)).2⟩)
  let c := fun n => (seq n).val
  have edges : ∀ n, (batchProblem lt).step S (c (n+1)) (c n) :=
    fun n => (Classical.choose_spec (chooseChild (seq n).val (seq n).property)).1
  obtain ⟨f,hr⟩ := chain_has_oracle c edges
  obtain ⟨t,i,ht,ha⟩ := (H f).1
  have grows : ∀ n, (c n).length ≥ n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [step_length (edges n)]; omega
  have contradiction := reachable_length_bound ht ha (hr (t.length+1))
  have tooLong := grows (t.length+1)
  omega

#print axioms reachable_length_bound
#print axioms chain_has_oracle
#print axioms correct_wf

/-- Append a finite run through a genuine omega-row of the available
order. Row entries increase with their numeric index; we traverse
them in reverse, ending at row 0. The old prefix is preserved.
The row may depend on the desired lower block in the adversary. -/
def Prefix.appendRow {lt : Nat → Nat → Prop}
    (p : Prefix lt) (row : Nat → Nat) (m : Nat)
    (inc : ∀ i j, i < j → lt (row i) (row j))
    (below : ∀ _h : 0 < p.length, ∀ i, lt (row i) (p.value (p.length-1))) :
    Prefix lt where
  length := p.length+m
  value := fun i => if i < p.length then p.value i else row (m-1-(i-p.length))
  descending := by
    intro i hi
    by_cases hj : i+1 < p.length
    · have hk : i < p.length := by omega
      simpa [hj,hk] using p.descending i hj
    · by_cases hk : i < p.length
      · have he : i+1=p.length := by omega
        have ei : i=p.length-1 := by omega
        simp only [ite_eq_left hk,ite_eq_right hj]
        rw [ei]
        exact below (by omega) _
      · simp only [ite_eq_right hk,ite_eq_right hj]
        apply inc
        omega

theorem Prefix.appendRow_initial {lt : Nat → Nat → Prop}
    (p : Prefix lt) (row : Nat → Nat) (m : Nat)
    (inc : ∀ i j, i < j → lt (row i) (row j))
    (below : ∀ _h : 0 < p.length, ∀ i, lt (row i) (p.value (p.length-1))) :
    p.InitialSegment (p.appendRow row m inc below) := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  intro i hi
  simp [Prefix.appendRow,hi]

theorem Prefix.appendRow_end {lt : Nat → Nat → Prop}
    (p : Prefix lt) (row : Nat → Nat) {m : Nat} (hm : 0<m)
    (inc : ∀ i j, i < j → lt (row i) (row j))
    (below : ∀ _h : 0 < p.length, ∀ i, lt (row i) (p.value (p.length-1))) :
    (p.appendRow row m inc below).value ((p.appendRow row m inc below).length-1) = row 0 := by
  unfold Prefix.appendRow
  simp only
  have h : ¬ p.length+m-1 < p.length := by omega
  simp only [ite_eq_right h]
  congr 1
  omega

#print axioms Prefix.appendRow
#print axioms Prefix.appendRow_initial
#print axioms Prefix.appendRow_end

/-- Every finite batch fits beneath an explicit numeric bound. -/
def horizon (q : Batch) : Nat := q.val.foldl max 0 + 1

theorem horizon_mem (q : Batch) : ∀ i ∈ q.val, i < horizon q := by
  have acc : ∀ (l : List Nat) (m : Nat), m ≤ l.foldl max m := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => intro m; exact Nat.le_trans (Nat.le_max_left m a) (ih _)
  have hmax : ∀ (l : List Nat) (m : Nat), ∀ j ∈ l, j ≤ l.foldl max m := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro m j hj
      simp only [List.foldl_cons,List.mem_cons] at hj ⊢
      rcases hj with rfl | hj
      · exact Nat.le_trans (Nat.le_max_right m j) (acc l _)
      · exact ih _ _ hj
  intro i hi
  exact Nat.lt_succ_of_le (hmax _ _ _ hi)

/-- One round at a committed prefix can end at the first point
of any supplied full increasing row below that prefix. -/
theorem round_to_row {lt : Nat → Nat → Prop}
    (p : Prefix lt) (S : (batchProblem lt).Strategy)
    (row : Nat → Nat) (inc : ∀ i j, i < j → lt (row i) (row j))
    (below : ∀ _h : 0 < p.length, ∀ i, lt (row i) (p.value (p.length-1)))
    {f : Nat → Nat} (hf : p.Extends f)
    {t : (batchProblem lt).Transcript} (h : (batchProblem lt).Reachable S f t)
    (ht : Within p t) {q : Batch} (hq : S t = .request q) :
    ∃ p' : Prefix lt, 0 < p'.length ∧ p.InitialSegment p' ∧
      p'.value (p'.length-1) = row 0 ∧
      ∃ u : (batchProblem lt).Transcript, (batchProblem lt).step S u t ∧
        (batchProblem lt).Reachable S p'.value u ∧ Within p' u := by
  let p' := p.appendRow row (horizon q) inc below
  have positive : 0 < horizon q := by unfold horizon; omega
  have initial := p.appendRow_initial row (horizon q) inc below
  have endAt := p.appendRow_end row positive inc below
  have cov : ∀ i ∈ q.val, i < p'.length := by
    intro i hi
    have e := horizon_mem q i hi
    change i < p.length + horizon q
    omega
  obtain ⟨step,reach,contain⟩ := extend_round initial S hf h ht hq cov
  exact ⟨p',by change 0 < p.length+horizon q; omega,initial,endAt,_,step,reach,contain⟩

#print axioms horizon_mem
#print axioms round_to_row

theorem force_two_from_row {lt : Nat → Nat → Prop}
    (p : Prefix lt) (S : (batchProblem lt).Strategy)
    (H : (batchProblem lt).Correct S)
    (row : Nat → Nat) (inc : ∀ i j, i < j → lt (row i) (row j))
    (below : ∀ _h : 0 < p.length, ∀ i, lt (row i) (p.value (p.length-1)))
    {f : Nat → Nat} (hf : p.Extends f)
    {t : (batchProblem lt).Transcript} (h : (batchProblem lt).Reachable S f t)
    (ht : Within p t) :
    ∃ u v, (batchProblem lt).step S u t ∧ (batchProblem lt).step S v u := by
  have pair : ∃ a b, lt b a := ⟨row 1,row 0,inc 0 1 (by decide)⟩
  obtain ⟨q,hq⟩ := must_request p S H pair (fun h => ⟨row 0,below h 0⟩) hf h ht
  obtain ⟨p',pos,old,endAt,u,step,reach,contain⟩ :=
    round_to_row p S (fun n => row (n+1)) (fun i j h => inc _ _ (by omega))
      (fun h i => below h _) hf h ht hq
  have available : ∀ _h : 0 < p'.length, ∃ y, lt y (p'.value (p'.length-1)) := by
    intro _
    rw [endAt]
    exact ⟨row 0,inc 0 1 (by decide)⟩
  obtain ⟨q',hq'⟩ := must_request p' S H pair available (fun _ _ => rfl) reach contain
  exact ⟨u,_,step,⟨p'.value,q',reach,hq',rfl⟩⟩

/-- Abstract block lower-bound induction. The block order is an
independent well-founded order; rows are actual infinite increasing
lists of possible numerical replies. The comparison recurrence for
L is that of 1 + the block position at every nonzero block, written
as an upper-cut equation to avoid presupposing a particular ordinal
notation. The conclusion is a lower bound on the *actual* strategy
rank at every compatible committed prefix. -/
theorem block_lower {Block : Type} {Rank : Type advRank}
    {lt : Nat → Nat → Prop} (bLt : Block → Block → Prop)
    (bw : WellFounded bLt)
    (row : Block → Nat → Nat)
    (inc : ∀ b i j, i < j → lt (row b i) (row b j))
    (cross : ∀ a b, bLt a b → ∀ i j, lt (row a i) (row b j))
    (S : (batchProblem lt).Strategy) (H : (batchProblem lt).Correct S)
    (le : Rank → Rank → Prop) (succ : Rank → Rank) (zero : Rank)
    (r : (batchProblem lt).Transcript → Rank)
    (R : Capability.Calibration.RankRecursion ((batchProblem lt).step S) le succ r)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    (bottom : ∀ a, le zero a)
    (L : Block → Rank)
    (eq : ∀ b, (∃ a, bLt a b) → ∀ upper,
      le (L b) upper ↔
      le (succ (succ zero)) upper ∧
        ∀ a, bLt a b → (∃ c, bLt c a) → le (succ (L a)) upper) :
    ∀ b, (∃ a, bLt a b) → ∀ (p : Prefix lt) (f : Nat → Nat)
      (t : (batchProblem lt).Transcript), p.Extends f →
      (batchProblem lt).Reachable S f t → Within p t →
      (∀ a, bLt a b → ∀ _h : 0 < p.length, ∀ i, lt (row a i) (p.value (p.length-1))) →
      le (L b) (r t) := by
  intro b
  induction b using bw.induction with
  | h b ih =>
    intro nonzero p f t hf ht hw rows
    obtain ⟨a0,ha0⟩ := nonzero
    obtain ⟨u,v,hu,hv⟩ := force_two_from_row p S H (row a0) (inc a0) (rows a0 ha0) hf ht hw
    have lowv : le (succ zero) (r u) :=
      trans _ _ _ (mono _ _ (bottom _)) ((R.exact u (r u)).mp (refl _) v hv)
    have twolow : le (succ (succ zero)) (r t) :=
      trans _ _ _ (mono _ _ lowv) ((R.exact t (r t)).mp (refl _) u hu)
    apply (eq b ⟨a0,ha0⟩ _).mpr
    refine ⟨twolow,?_⟩
    intro a hab nz
    have pair : ∃ x y, lt y x := ⟨row a0 1,row a0 0,inc a0 0 1 (by decide)⟩
    obtain ⟨q,hq⟩ := must_request p S H pair
      (fun hp => ⟨row a0 0,rows a0 ha0 hp 0⟩) hf ht hw
    obtain ⟨p',positive,old,endAt,u,step,reach,contain⟩ :=
      round_to_row p S (row a) (inc a) (rows a hab) hf ht hw hq
    have lower : le (L a) (r u) := ih a hab nz p' p'.value u
      (fun _ _ => rfl) reach contain (by
        intro c hca _ i
        rw [endAt]
        exact cross c a hca i 0)
    exact trans _ _ _ (mono _ _ lower) ((R.exact t (r t)).mp (refl _) u step)

theorem block_lower_below {Block : Type} {Rank : Type advRank}
    {lt : Nat → Nat → Prop} (bLt : Block → Block → Prop)
    (bw : WellFounded bLt) (top : Block)
    (tr : ∀ a b c, bLt a b → bLt b c → bLt a c)
    (row : Block → Nat → Nat)
    (inc : ∀ b, bLt b top → ∀ i j, i < j → lt (row b i) (row b j))
    (cross : ∀ a b, bLt a b → bLt b top → ∀ i j, lt (row a i) (row b j))
    (S : (batchProblem lt).Strategy) (H : (batchProblem lt).Correct S)
    (le : Rank → Rank → Prop) (succ : Rank → Rank) (zero : Rank)
    (r : (batchProblem lt).Transcript → Rank)
    (R : Capability.Calibration.RankRecursion ((batchProblem lt).step S) le succ r)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    (bottom : ∀ a, le zero a)
    (L : Block → Rank)
    (eq : ∀ b, (∃ a, bLt a b) → ∀ upper,
      le (L b) upper ↔
      le (succ (succ zero)) upper ∧
        ∀ a, bLt a b → (∃ c, bLt c a) → le (succ (L a)) upper) :
    ∀ b, (b = top ∨ bLt b top) → (∃ a, bLt a b) → ∀ (p : Prefix lt) (f : Nat → Nat)
      (t : (batchProblem lt).Transcript), p.Extends f →
      (batchProblem lt).Reachable S f t → Within p t →
      (∀ a, bLt a b → ∀ _h : 0 < p.length, ∀ i, lt (row a i) (p.value (p.length-1))) →
      le (L b) (r t) := by
  intro b
  induction b using bw.induction with
  | h b ih =>
    intro btop nonzero p f t hf ht hw rows
    have bt : ∀ a, bLt a b → bLt a top := by
      intro a hab
      rcases btop with e | e
      · simpa [e] using hab
      · exact tr _ _ _ hab e
    obtain ⟨a0,ha0⟩ := nonzero
    obtain ⟨u,v,hu,hv⟩ := force_two_from_row p S H (row a0) (inc a0 (bt a0 ha0)) (rows a0 ha0) hf ht hw
    have lowv : le (succ zero) (r u) :=
      trans _ _ _ (mono _ _ (bottom _)) ((R.exact u (r u)).mp (refl _) v hv)
    have twolow : le (succ (succ zero)) (r t) :=
      trans _ _ _ (mono _ _ lowv) ((R.exact t (r t)).mp (refl _) u hu)
    apply (eq b ⟨a0,ha0⟩ _).mpr
    refine ⟨twolow,?_⟩
    intro a hab nz
    have pair : ∃ x y, lt y x := ⟨row a0 1,row a0 0,inc a0 (bt a0 ha0) 0 1 (by decide)⟩
    obtain ⟨q,hq⟩ := must_request p S H pair
      (fun hp => ⟨row a0 0,rows a0 ha0 hp 0⟩) hf ht hw
    obtain ⟨p',positive,old,endAt,u,step,reach,contain⟩ :=
      round_to_row p S (row a) (inc a (bt a hab)) (rows a hab) hf ht hw hq
    have lower : le (L a) (r u) := ih a hab (Or.inr (bt a hab)) nz p' p'.value u
      (fun _ _ => rfl) reach contain (by
        intro c hca _ i
        rw [endAt]
        exact cross c a hca (bt a hab) i 0)
    exact trans _ _ _ (mono _ _ lower) ((R.exact t (r t)).mp (refl _) u step)


#print axioms block_lower_below
#print axioms force_two_from_row
#print axioms block_lower

#print axioms Prefix.refute
#print axioms reachable_transfer
#print axioms cannot_answer
end OrdinalAnalysis.ReadingAdversary
