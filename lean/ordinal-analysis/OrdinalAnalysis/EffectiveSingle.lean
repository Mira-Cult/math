import OrdinalAnalysis.EffectivePosition
import OrdinalAnalysis.BatchedUpper
import OrdinalAnalysis.SingleAdversary

set_option autoImplicit false
namespace OrdinalAnalysis.EffectiveSingle
open ReadingAdversary

def swapIndex (i : Nat) : Nat :=
  match i with | 0 => 1 | 1 => 0 | i+2 => i+2

def one (i : Nat) : Batch := ⟨[i],by simp⟩

def replies {lt : Nat→Nat→Prop} (t : (batchProblem lt).Transcript) : List Nat :=
  t.map (fun qr => qr.2.headD 0)

def swapFirst (xs : List Nat) : List Nat :=
  match xs with | a::b::tail => b::a::tail | l => l

def strategy (lt : Nat→Nat→Prop) [DecidableRel lt]
    (t : (batchProblem lt).Transcript) : (batchProblem lt).Action :=
  if t.length<2 then .request (one (swapIndex t.length))
  else match BatchedUpper.firstFail lt (swapFirst (replies t)) with
    | some i => .answer i
    | none => .request (one (swapIndex t.length))

theorem requested {lt : Nat→Nat→Prop} [DecidableRel lt]
    (t : (batchProblem lt).Transcript) {q : (batchProblem lt).Request}
    (h : strategy lt t=.request q) : q=one (swapIndex t.length) := by
  unfold strategy at h
  split at h
  · exact (ReadingProblem.Action.request.inj h).symm
  · split at h
    · cases h
    · exact (ReadingProblem.Action.request.inj h).symm

theorem single (lt : Nat→Nat→Prop) [DecidableRel lt] :
    SingleAdversary.Single (strategy lt) :=
  fun t q h => ⟨swapIndex t.length,by rw [requested t h];rfl⟩

theorem replies_reachable {lt : Nat→Nat→Prop} [DecidableRel lt]
    (f : Nat→Nat) (t : (batchProblem lt).Transcript)
    (h : (batchProblem lt).Reachable (strategy lt) f t) :
    replies t=(List.range t.length).map (f ∘ swapIndex) := by
  induction h with
  | initial => rfl
  | @query t q ht hq ih =>
    have eq := requested t hq
    let appendVal : List Nat := [f (swapIndex t.length)]
    have new : replies (t++[(q,(batchProblem lt).respond f q)]) = replies t++appendVal := by
      rw [eq]
      exact (List.map_append (f := fun qr : Batch×List Nat => qr.2.headD 0) (l₁:=t)
        (l₂:=[(one (swapIndex t.length),[f (swapIndex t.length)])])).trans
        rfl
    rw [new,ih,List.length_append]
    simp [List.range_succ,appendVal,Function.comp_def]

theorem swap_range (f : Nat→Nat) (n : Nat) (h : 2≤n) :
    swapFirst ((List.range n).map (f ∘ swapIndex))=(List.range n).map f := by
  have e : n=2+(n-2) := by omega
  rw [e]
  have split : List.range (2+(n-2))=[0,1]++List.range' 2 (n-2) := by
    simpa [List.range_eq_range',show List.range' 0 2=[0,1] from rfl] using
      (List.range'_append (s:=0) (m:=2) (n:=n-2) (step:=1)).symm
  rw [split,List.map_append,List.map_append]
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,swapFirst,
    Function.comp_def,swapIndex]
  congr 2
  apply List.map_congr_left
  intro i hi
  have bound : 2≤i := (List.mem_range'_1.mp hi).1
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => omega
    | succ i => rfl

theorem ordered_reachable {lt : Nat→Nat→Prop} [DecidableRel lt]
    (f : Nat→Nat) (t : (batchProblem lt).Transcript)
    (h : (batchProblem lt).Reachable (strategy lt) f t) (len : 2≤t.length) :
    swapFirst (replies t)=(List.range t.length).map f := by
  rw [replies_reachable f t h]
  exact swap_range f t.length len

theorem answer_of_fail {lt : Nat→Nat→Prop} [DecidableRel lt]
    (t : (batchProblem lt).Transcript) (i : Nat) (h : 2≤t.length)
    (fail : BatchedUpper.firstFail lt (swapFirst (replies t))=some i) :
    strategy lt t=.answer i := by simp [strategy,Nat.not_lt_of_ge h,fail]

theorem request_if_none {lt : Nat→Nat→Prop} [DecidableRel lt]
    (t : (batchProblem lt).Transcript)
    (none : BatchedUpper.firstFail lt (swapFirst (replies t))=none) :
    strategy lt t=.request (one (swapIndex t.length)) := by simp [strategy,none]

theorem first_output {lt : Nat→Nat→Prop} [DecidableRel lt]
    (f : Nat→Nat) (t : (batchProblem lt).Transcript) (i : Nat)
    (hr : (batchProblem lt).Reachable (strategy lt) f t)
    (h : strategy lt t=.answer i) :
    ¬lt (f (i+1)) (f i) ∧ ∀ j, j<i → lt (f (j+1)) (f j) := by
  have len : 2≤t.length := by
    by_cases hlen : t.length<2
    · simp [strategy,hlen] at h
    · omega
  have fail : BatchedUpper.firstFail lt (swapFirst (replies t))=some i := by
    unfold strategy at h
    simp only [Nat.not_lt_of_ge len,ite_false] at h
    cases hf : BatchedUpper.firstFail lt (swapFirst (replies t)) with
    | none => simp [hf] at h
    | some j => simp only [hf] at h; exact congrArg some (ReadingProblem.Action.answer.inj h)
  rw [ordered_reachable f t hr len] at fail
  exact BatchedUpper.firstFail_some f _ i fail

/-- Once the observed f(1) has finite position x, failure must occur
before its mathematical position plus two, irrespective of replies. -/
theorem stop_at {lt : Nat→Nat→Prop} [DecidableRel lt]
    (D : FinitePosition.OmegaCopy lt) (f : Nat→Nat)
    (t : (batchProblem lt).Transcript) (hr : (batchProblem lt).Reachable (strategy lt) f t)
    (bound : D.position (f 1)+3≤t.length) :
    ∃ i, strategy lt t=.answer i := by
  obtain ⟨j,hj,bad⟩ := FinitePosition.fail_within D D.position (fun _ _ => Nat.le_refl _) f
  have len : 2≤t.length := by omega
  cases fail : BatchedUpper.firstFail lt (swapFirst (replies t)) with
  | some i => exact ⟨i,answer_of_fail t i len fail⟩
  | none =>
    rw [ordered_reachable f t hr len] at fail
    exact False.elim (bad (BatchedUpper.firstFail_none f _ fail j (by omega)))

theorem correct {lt : Nat→Nat→Prop} [DecidableRel lt] (D : FinitePosition.OmegaCopy lt) :
    (batchProblem lt).Correct (strategy lt) := by
  intro f
  constructor
  · have reachTo : ∀ n : Nat,
      (∃ t i, (batchProblem lt).Reachable (strategy lt) f t ∧ strategy lt t=.answer i) ∨
        ∃ t, (batchProblem lt).Reachable (strategy lt) f t ∧ t.length=n := by
      intro n
      induction n with
      | zero => exact Or.inr ⟨[],.initial,rfl⟩
      | succ n ih =>
        rcases ih with done|⟨t,hr,len⟩
        · exact Or.inl done
        · cases e : strategy lt t with
          | answer i => exact Or.inl ⟨t,i,hr,e⟩
          | request q =>
            exact Or.inr ⟨_,.query hr e,by simp [len]⟩
    rcases reachTo (D.position (f 1)+3) with done|⟨t,hr,len⟩
    · exact done
    · obtain ⟨i,hi⟩ := stop_at D f t hr (Nat.le_of_eq len.symm)
      exact ⟨t,i,hr,hi⟩
  · intro t i hr ans
    exact (first_output f t i hr ans).1

/-- The header remembers f(1) on every actual reached transcript.
This does not assume oracle values are computable. -/
def header (x : Nat) : Batch×List Nat := (one 1,[x])

theorem header_value {lt : Nat→Nat→Prop} [DecidableRel lt]
    (f : Nat→Nat) (t : (batchProblem lt).Transcript)
    (h : (batchProblem lt).Reachable (strategy lt) f t)
    (x : Nat) (hm : (header x : (batchProblem lt).Request×(batchProblem lt).Reply)∈t) :
    f 1=x := by
  have eq := reachable_receipts h (header x) hm
  change [x]=[f 1] at eq
  exact (List.cons.inj eq).1.symm

universe rankU

/-- Remaining rank at every reached transcript containing the first
reply is bounded by a natural ordinal. The cap uses the mathematical
finite position, but the strategy itself does not compute that cap. -/
theorem rank_header {lt : Nat→Nat→Prop} [DecidableRel lt]
    (D : FinitePosition.OmegaCopy lt) {Rank : Type rankU}
    {le : Rank→Rank→Prop} {succ : Rank→Rank}
    {rank : (batchProblem lt).Transcript→Rank}
    (R : Capability.Calibration.RankRecursion ((batchProblem lt).step (strategy lt)) le succ rank)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    (num : Nat→Rank) (stepEq : ∀ k, num (k+1)=succ (num k))
    (x : Nat) :
    ∀ fuel (t : (batchProblem lt).Transcript),
      D.position x+3-t.length=fuel →
      (header x : (batchProblem lt).Request×(batchProblem lt).Reply) ∈ t →
      le (rank t) (num fuel) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro t fe hm
    apply (R.exact _ _).mpr
    rintro u ⟨f,q,hr,hq,rfl⟩
    have f1 := header_value f t hr x hm
    have lenBound : t.length<D.position x+3 := by
      by_cases he : D.position x+3≤t.length
      · have he' : D.position (f 1)+3≤t.length := by rwa [f1]
        obtain ⟨i,hi⟩ := stop_at D f t hr he'
        rw [hi] at hq
        cases hq
      · omega
    let u := t++[(q,(batchProblem lt).respond f q)]
    have len : u.length=t.length+1 := by simp [u]
    have less : D.position x+3-u.length<fuel := by omega
    have mem : (header x : (batchProblem lt).Request×(batchProblem lt).Reply)∈u :=
      List.mem_append_left _ hm
    have h := ih _ less u rfl mem
    have eq : fuel=(D.position x+3-u.length)+1 := by omega
    rw [eq,stepEq]
    exact mono _ _ h

theorem rank_upper {lt : Nat→Nat→Prop} [DecidableRel lt] (D : FinitePosition.OmegaCopy lt)
    {Rank : Type rankU} {le : Rank→Rank→Prop} {succ : Rank→Rank}
    {rank : (batchProblem lt).Transcript→Rank}
    (R : Capability.Calibration.RankRecursion ((batchProblem lt).step (strategy lt)) le succ rank)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    (num : Nat→Rank) (stepEq : ∀ k, num (k+1)=succ (num k))
    (limit : Rank) (all : ∀ k, le (num k) limit) :
    le (rank []) limit := by
  apply (R.exact _ _).mpr
  rintro u ⟨f,q,hr,hq,rfl⟩
  have qe : q=one 1 := requested [] hq
  subst q
  let t : (batchProblem lt).Transcript := [header (f 1)]
  have h := rank_header D R mono num stepEq (f 1) (D.position (f 1)+2) t
    (by change D.position (f 1)+3-1=D.position (f 1)+2;omega) (by exact List.mem_cons_self)
  exact trans _ _ _ (mono _ _ h) (by rw [←stepEq]; exact all _)

#print axioms rank_upper
#print axioms correct
#print axioms first_output
end OrdinalAnalysis.EffectiveSingle
