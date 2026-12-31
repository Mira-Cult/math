import OrdinalAnalysis.Strategies
import OrdinalAnalysis.Notation
set_option autoImplicit false
universe v
namespace OrdinalAnalysis.Chronological

abbrev Batch := {q : List Nat // q ≠ []}

abbrev problem (lt : Nat → Nat → Prop) : ReadingProblem where
  Oracle := Nat → Nat
  Request := Batch
  Reply := List Nat
  Answer := Nat
  respond := fun f q => q.val.map f
  correct := fun f i => ¬ lt (f (i+1)) (f i)

def one (i : Nat) : Batch := ⟨[i],by simp⟩

def transcript (f : Nat → Nat) : Nat → List (Batch × List Nat)
  | 0 => []
  | n+1 => transcript f n ++ [(one n,[f n])]

theorem transcriptLen (f : Nat → Nat) (n : Nat) : (transcript f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [transcript,ih]

def strategy (lt : Nat → Nat → Prop) [DecidableRel lt] : (problem lt).Strategy :=
  fun t =>
    let l : List (Batch × List Nat) := t
    match l.reverse with
    | (_,[b])::(_,[a])::_ =>
      if lt b a then .request (one l.length) else .answer (l.length-2)
    | _ => .request (one l.length)

theorem start (lt : Nat → Nat → Prop) [DecidableRel lt] (f : Nat → Nat) :
    strategy lt (transcript f 0) = .request (one 0) := rfl

theorem first (lt : Nat → Nat → Prop) [DecidableRel lt] (f : Nat → Nat) :
    strategy lt (transcript f 1) = .request (one 1) := rfl

theorem later (lt : Nat → Nat → Prop) [DecidableRel lt] (f : Nat → Nat) (n : Nat) :
    strategy lt (transcript f (n+2)) =
      if lt (f (n+1)) (f n) then .request (one (n+2)) else .answer n := by
  have eq : (transcript f (n+2)).reverse =
      (one (n+1),[f (n+1)]) :: (one n,[f n]) :: (transcript f n).reverse := by
    simp [transcript,List.reverse_append]
  simp only [strategy]
  rw [eq,transcriptLen]
  simp

theorem request_index (lt : Nat → Nat → Prop) [DecidableRel lt]
    (t : (problem lt).Transcript) {q : (problem lt).Request}
    (h : strategy lt t = .request q) :
    q = one t.length := by
  simp only [strategy] at h
  split at h
  · split at h
    · exact (ReadingProblem.Action.request.inj h).symm
    · cases h
  · exact (ReadingProblem.Action.request.inj h).symm

theorem reachable_canonical (lt : Nat → Nat → Prop) [DecidableRel lt]
    {f : Nat → Nat} {t : (problem lt).Transcript}
    (h : (problem lt).Reachable (strategy lt) f t) :
    t = transcript f t.length := by
  induction h with
  | initial => rfl
  | @query t q h hq ih =>
    have e := request_index lt t hq
    subst q
    change List.append t [(one t.length, [f t.length])] =
      transcript f (List.append t [(one t.length,[f t.length])]).length
    have len : (List.append t [(one t.length,[f t.length])]).length = t.length+1 := by simp
    rw [len,transcript]
    exact congrArg (fun l => l ++ [(one t.length,[f t.length])]) ih

theorem least_index (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ i, i<n → ¬ P i := by
  classical
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i, i<n ∧ P i
    · obtain ⟨i,hi,hp⟩ := h
      exact ih i hi hp
    · exact ⟨n,hn,fun i hi hp => h ⟨i,hi,hp⟩⟩

theorem has_failure {lt : Nat → Nat → Prop} (h : WellFounded lt)
    (f : Nat → Nat) : ∃ i, ¬ lt (f (i+1)) (f i) := by
  classical
  by_cases hex : ∃ i, ¬ lt (f (i+1)) (f i)
  · exact hex
  · have all : ∀ i, lt (f (i+1)) (f i) := by
      intro i
      apply Classical.byContradiction
      intro hn
      exact hex ⟨i,hn⟩
    have falseAt : ∀ x, ∀ i, f i = x → False := by
      intro x
      induction x using h.induction with
      | h x ih =>
        intro i e
        apply ih (f (i+1)) (by rw [←e]; exact all i) (i+1) rfl
    exact False.elim (falseAt (f 0) 0 rfl)

theorem reachable_until (lt : Nat → Nat → Prop) [DecidableRel lt]
    (f : Nat → Nat) (n : Nat)
    (h : ∀ i, i+1<n-1 → lt (f (i+1)) (f i)) :
    (problem lt).Reachable (strategy lt) f (transcript f n) := by
  induction n with
  | zero => exact .initial
  | succ n ih =>
    have hr := ih (fun i hi => h i (by omega))
    have req : strategy lt (transcript f n) = .request (one n) := by
      cases n with
      | zero => exact start lt f
      | succ n =>
        cases n with
        | zero => exact first lt f
        | succ n =>
          rw [later]
          have hpass : lt (f (n+1)) (f n) := h n (by omega)
          simp [hpass]
    exact .query hr req

theorem correct (lt : Nat → Nat → Prop) [DecidableRel lt] (h : WellFounded lt) :
    (problem lt).Correct (strategy lt) := by
  intro f
  constructor
  · obtain ⟨n,fail,earlier⟩ := least_index (fun i => ¬ lt (f (i+1)) (f i)) (has_failure h f)
    have hr : (problem lt).Reachable (strategy lt) f (transcript f (n+2)) :=
      reachable_until lt f (n+2) (fun i hi => Classical.byContradiction (fun e => earlier i (by omega) e))
    exact ⟨_,n,hr,by rw [later]; simp [fail]⟩
  · intro t i ht ha
    have e := reachable_canonical lt ht
    rw [e] at ha
    generalize t.length = n at ha
    cases n with
    | zero => rw [start] at ha; cases ha
    | succ n =>
      cases n with
      | zero => rw [first] at ha; cases ha
      | succ k =>
        rw [later] at ha
        split at ha
        · cases ha
        · cases ha
          assumption
theorem reachable_prefix_descends (lt : Nat → Nat → Prop) [DecidableRel lt]
    {f : Nat → Nat} {t : (problem lt).Transcript}
    (h : (problem lt).Reachable (strategy lt) f t) :
    ∀ i, i+2<t.length → lt (f (i+1)) (f i) := by
  induction h with
  | initial => simp
  | @query t q ht hq ih =>
    intro i hi
    have len : (t ++ [(q,(problem lt).respond f q)]).length = t.length+1 := by simp
    rw [len] at hi
    by_cases before : i+2<t.length
    · exact ih i before
    · have e : t.length=i+2 := by omega
      have can := reachable_canonical lt ht
      rw [can,e,later] at hq
      by_cases pass : lt (f (i+1)) (f i)
      · exact pass
      · simp [pass] at hq

theorem transcript_agree (f f' : Nat → Nat) (n : Nat)
    (h : ∀ i, i<n → f i = f' i) :
    transcript f n = transcript f' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [transcript,transcript,ih (fun i hi => h i (by omega)),h n (by omega)]

/-- From any actual question at a canonical prefix, every possible
next natural reply is an actual child of the same transcript tree. -/
theorem every_reply (lt : Nat → Nat → Prop) [DecidableRel lt]
    {f : Nat → Nat} {t : (problem lt).Transcript}
    (ht : (problem lt).Reachable (strategy lt) f t)
    {q : Batch} (hq : strategy lt t = .request q) (y : Nat) :
    let u := t ++ [(one t.length,[y])]
    (problem lt).step (strategy lt) u t := by
  let n := t.length
  let f' := fun i => if i=n then y else f i
  have eq := transcript_agree f f' n (fun i hi => by
    have hn : i ≠ n := by omega
    simp [f',hn])
  have can := reachable_canonical lt ht
  have hpre := reachable_prefix_descends lt ht
  have hr : (problem lt).Reachable (strategy lt) f' (transcript f' n) :=
    reachable_until lt f' n (fun i hi => by
      have ni : i≠n := by omega
      have ni' : i+1≠n := by omega
      simpa [f',ni,ni'] using hpre i (by omega))
  rw [←eq,←can] at hr
  have hqi := request_index lt t hq
  rw [hqi] at hq
  refine ⟨f',one t.length,hr,hq,?_⟩
  simp [problem,one,f',n]

#print axioms reachable_prefix_descends
#print axioms transcript_agree
#print axioms every_reply

def Last (t : List (Batch × List Nat)) (x : Nat) : Prop :=
  ∃ q rest, t.reverse = (q,[x])::rest

theorem append_last (t : List (Batch × List Nat)) (y : Nat) :
    Last (t ++ [(one t.length,[y])]) y := by
  exact ⟨one t.length,t.reverse,by simp [List.reverse_append]⟩

theorem after_reply (lt : Nat → Nat → Prop) [DecidableRel lt]
    {t : (problem lt).Transcript} {x : Nat} (last : Last t x) (y : Nat) :
    strategy lt (t ++ [(one t.length,[y])]) =
      if lt y x then .request (one (t.length+1)) else .answer (t.length+1-2) := by
  obtain ⟨q,rest,e⟩ := last
  simp only [strategy,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,e,
    List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  rfl

theorem first_reply_live (lt : Nat → Nat → Prop) [DecidableRel lt] (y : Nat) :
    strategy lt [(one 0,[y])] = .request (one 1) := rfl

theorem terminal_zero {lt : Nat → Nat → Prop} [DecidableRel lt]
    {Rank : Type v} {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {zero : Rank} {r : (problem lt).Transcript → Rank}
    (R : Capability.Calibration.RankRecursion ((problem lt).step (strategy lt)) le succ r)
    (bottom : ∀ a, le zero a)
    {t : (problem lt).Transcript} {i : Nat} (a : strategy lt t = .answer i) :
    RankEquivalence le (r t) zero := by
  constructor
  · apply (R.exact t zero).mpr
    rintro u ⟨f,q,ht,hr,he⟩
    rw [a] at hr
    cases hr
  · exact bottom _

/-- Exact rank at every actual live chronological prefix with last
value x, in an independently specified ordinal rank algebra.
The recurrence for posPlus is the ordinal identity 1+pos(x),
expressed by upper-bound cuts. No assumption is made about the
strategy's rank beyond its actual query-tree rank recursion. -/
theorem remaining_rank {Rank : Type v}
    (lt : Nat → Nat → Prop) [DecidableRel lt] (wf : WellFounded lt)
    (irrefl : ∀ x, ¬ lt x x)
    (le : Rank → Rank → Prop) (succ : Rank → Rank) (zero : Rank)
    (Rnk : (problem lt).Transcript → Rank)
    (R : Capability.Calibration.RankRecursion ((problem lt).step (strategy lt)) le succ Rnk)
    (bottom : ∀ a, le zero a)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    (posPlus : Nat → Rank)
    (eq : ∀ x upper, le (posPlus x) upper ↔
      le (succ zero) upper ∧ ∀ y, lt y x → le (succ (posPlus y)) upper) :
    ∀ x t f, (problem lt).Reachable (strategy lt) f t → Last t x →
      (∃ q, strategy lt t = .request q) →
      RankEquivalence le (Rnk t) (posPlus x) := by
  intro x
  induction x using wf.induction with
  | h x ih =>
    intro t f ht last live
    obtain ⟨q,hq⟩ := live
    constructor
    · apply (R.exact t _).mpr
      intro u hu
      obtain ⟨o,batch,hr,req,rfl⟩ := hu
      have qb := request_index lt t req
      subst batch
      let y := o t.length
      let u := t ++ [(one t.length,[y])]
      have huReach : (problem lt).Reachable (strategy lt) o u := .query hr req
      have dec := after_reply lt last y
      have low := (eq x (posPlus x)).mp (refl _)
      by_cases pass : lt y x
      · have huLive : ∃ q, strategy lt u = .request q :=
          ⟨_,by simpa [u,pass] using dec⟩
        have e := ih y pass u o huReach (append_last t y) huLive
        exact trans _ _ _ (mono _ _ e.forward) (low.2 y pass)
      · have huTerm : strategy lt u = .answer (t.length+1-2) := by simpa [u,pass] using dec
        have e := terminal_zero R bottom huTerm
        exact trans _ _ _ (mono _ _ e.forward) low.1
    · apply (eq x (Rnk t)).mpr
      constructor
      · let u := t ++ [(one t.length,[x])]
        have hstep : (problem lt).step (strategy lt) u t := every_reply lt ht hq x
        have huTerm : strategy lt u = .answer (t.length+1-2) := by
          simpa [u,irrefl x] using after_reply lt last x
        have e := terminal_zero R bottom huTerm
        exact trans _ _ _ (mono _ _ e.backward) ((R.exact t (Rnk t)).mp (refl _) u hstep)
      · intro y pass
        let u := t ++ [(one t.length,[y])]
        have hstep : (problem lt).step (strategy lt) u t := every_reply lt ht hq y
        have preserved := hstep
        obtain ⟨o,batch,hr,req,he⟩ := hstep
        have huReach : (problem lt).Reachable (strategy lt) o u := by rw [he]; exact .query hr req
        have huLive : ∃ q, strategy lt u = .request q :=
          ⟨_,by simpa [u,pass] using after_reply lt last y⟩
        have e := ih y pass u o huReach (append_last t y) huLive
        exact trans _ _ _ (mono _ _ e.backward) ((R.exact t (Rnk t)).mp (refl _) u preserved)

/-- The launch rank is lambda when its cut is the supremum of
successors of the exact last-value ranks. This is the chronological
rank lemma at the genuine initial transcript. -/
theorem launch_rank {Rank : Type v}
    (lt : Nat → Nat → Prop) [DecidableRel lt] (wf : WellFounded lt)
    (irrefl : ∀ x, ¬ lt x x)
    (le : Rank → Rank → Prop) (succ : Rank → Rank) (zero : Rank)
    (Rnk : (problem lt).Transcript → Rank)
    (R : Capability.Calibration.RankRecursion ((problem lt).step (strategy lt)) le succ Rnk)
    (bottom : ∀ a, le zero a)
    (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b))
    (posPlus : Nat → Rank) (lambda : Rank)
    (eq : ∀ x upper, le (posPlus x) upper ↔
      le (succ zero) upper ∧ ∀ y, lt y x → le (succ (posPlus y)) upper)
    (launchEq : ∀ upper, le lambda upper ↔ ∀ x, le (succ (posPlus x)) upper) :
    RankEquivalence le (Rnk []) lambda := by
  have hrem := remaining_rank lt wf irrefl le succ zero Rnk R bottom refl trans mono posPlus eq
  constructor
  · apply (R.exact [] lambda).mpr
    rintro u ⟨f,q,hr,req,rfl⟩
    have qe := request_index lt [] req
    subst q
    let x := f 0
    let u : (problem lt).Transcript := [(one 0,[x])]
    have reach : (problem lt).Reachable (strategy lt) f u := .query hr req
    have last : Last u x := ⟨one 0,[],rfl⟩
    have e := hrem x u f reach last ⟨_,first_reply_live lt x⟩
    exact trans _ _ _ (mono _ _ e.forward) ((launchEq lambda).mp (refl _) x)
  · apply (launchEq (Rnk [])).mpr
    intro x
    let f : Nat → Nat := fun _ => x
    let u : (problem lt).Transcript := [(one 0,[x])]
    have reach : (problem lt).Reachable (strategy lt) f u := .query .initial rfl
    have last : Last u x := ⟨one 0,[],rfl⟩
    have e := hrem x u f reach last ⟨_,first_reply_live lt x⟩
    have step : (problem lt).step (strategy lt) u [] := ⟨f,one 0,.initial,rfl,rfl⟩
    exact trans _ _ _ (mono _ _ e.backward) ((R.exact [] (Rnk [])).mp (refl _) u step)

#print axioms remaining_rank
#print axioms launch_rank

#print axioms reachable_canonical
#print axioms has_failure
#print axioms reachable_until
#print axioms correct
end OrdinalAnalysis.Chronological
