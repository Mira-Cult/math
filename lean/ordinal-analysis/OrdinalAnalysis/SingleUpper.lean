import OrdinalAnalysis.BatchedUpper
import OrdinalAnalysis.SingleAdversary

set_option autoImplicit false
namespace OrdinalAnalysis.SingleUpper
open ReadingAdversary

/-- Reconstructible control state of a one-cell reader. In scan mode
the fixed cap is justified by a failed probe, not evaluated as an
oracle test. -/
inductive State where
  | start
  | jump (i x : Nat)
  | scan (cap i : Nat) (previous : Option Nat)
  | done (i : Nat)
deriving Inhabited

def one (i : Nat) : Batch := ⟨[i], by simp⟩

def address {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    (D : BatchedUpper.BlockCopy A blt lt) : State→Nat
  | .start => D.n
  | .jump i x => i+D.coord x+1
  | .scan _ i _ => i
  | .done i => i

def update {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (s : State) (y : Nat) : State :=
  match s with
  | .start => match D.block y with
    | none => .scan D.n 0 none
    | some _ => .jump D.n y
  | .jump i x =>
    let j := address D (.jump i x)
    match D.block x,D.block y with
    | some b,some a => if blt a b then .jump j y else .scan j 0 none
    | _,_ => .scan j 0 none
  | .scan cap i prev =>
    match prev with
    | none => .scan cap (i+1) (some y)
    | some x => if lt y x then .scan cap (i+1) (some y) else .done (i-1)
  | .done i => .done i

def control {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (t : (batchProblem lt).Transcript) : State :=
  t.foldl (fun s qr => update D s (qr.2.headD 0)) .start

def strategy {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (t : (batchProblem lt).Transcript) :
    (batchProblem lt).Action :=
  match control D t with
  | .done i => .answer i
  | s => .request (one (address D s))

def live : State→Prop
  | .done _ => False
  | _ => True

theorem req_of_live {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (t : (batchProblem lt).Transcript)
    (h : live (control D t)) :
    strategy D t=.request (one (address D (control D t))) := by
  unfold strategy
  cases e : control D t <;> simp_all [live]

theorem live_of_request {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (t : (batchProblem lt).Transcript)
    {q : Batch} (h : strategy D t=.request q) :
    live (control D t) ∧ q=one (address D (control D t)) := by
  unfold strategy at h
  cases e : control D t <;> simp_all [live]
  all_goals exact (ReadingProblem.Action.request.inj h).symm

theorem answer_of_done {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (t : (batchProblem lt).Transcript)
    (i : Nat) (h : control D t=.done i) : strategy D t=.answer i := by
  simp [strategy,h]

theorem single {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) : SingleAdversary.Single (strategy D) :=
  fun t q h => ⟨address D (control D t),by rw [(live_of_request D t h).2];rfl⟩

theorem next_control {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (t : (batchProblem lt).Transcript)
    {q : (batchProblem lt).Request} (h : strategy D t=.request q) (f : Nat→Nat) :
    control D (t++[(q,(batchProblem lt).respond f q)]) =
      update D (control D t) (f (address D (control D t))) := by
  rw [(live_of_request D t h).2]
  exact List.foldl_append
    (f := fun s (qr : Batch×List Nat) => update D s (qr.2.headD 0))
    (b := .start) (l := t)
    (l' := [(one (address D (control D t)),[f (address D (control D t))])])

/-- Existential failed probe certificate. Scan mode additionally
records that its prefix is genuinely descending so far, and its
previous value is the immediately preceding oracle cell. -/
def invariant {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    (D : BatchedUpper.BlockCopy A blt lt) (f : Nat→Nat) : State→Prop
  | .start => True
  | .jump i x => x=f i ∧ ∃ b, D.block x=some b ∧ blt b D.top
  | .scan cap i prev =>
    (∃ j, j<cap ∧ ¬lt (f (j+1)) (f j)) ∧ i≤cap ∧
    (∀ j, j+1<i → lt (f (j+1)) (f j)) ∧
    (if i=0 then prev=none else prev=some (f (i-1)))
  | .done i => ¬lt (f (i+1)) (f i) ∧ ∀ j, j<i → lt (f (j+1)) (f j)

theorem start_fail {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    (D : BatchedUpper.BlockCopy A blt lt) (f : Nat→Nat)
    (h : D.block (f D.n)=none) : ∃ j, j<D.n ∧ ¬lt (f (j+1)) (f j) := by
  classical
  apply Classical.byContradiction
  intro no
  have pass : ∀ i, i<D.n → lt (f (i+1)) (f i) := by
    intro i hi
    exact Classical.byContradiction fun n => no ⟨i,hi,n⟩
  obtain ⟨b,hb⟩ := BatchedUpper.first_block D f pass
  rw [h] at hb
  cases hb

theorem jump_fail {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    (D : BatchedUpper.BlockCopy A blt lt)
    (tr : ∀ a b c, blt a b → blt b c → blt a c)
    (f : Nat→Nat) (i : Nat) (b : A) (h : D.block (f i)=some b)
    (noLower : ∀ a, D.block (f (address D (.jump i (f i))))=some a → ¬blt a b) :
    ∃ j, j<address D (.jump i (f i)) ∧ ¬lt (f (j+1)) (f j) := by
  classical
  apply Classical.byContradiction
  intro no
  have pass : ∀ j, j<D.coord (f i)+1 → lt (f (i+j+1)) (f (i+j)) := by
    intro j hj
    exact Classical.byContradiction fun hbad => no ⟨i+j,by simp only [address]; omega,hbad⟩
  obtain ⟨a,ha,ab⟩ := BatchedUpper.next_block D tr f i b h pass
  exact noLower a (by simpa [address,Nat.add_assoc] using ha) ab

theorem scan_progress {lt : Nat→Nat→Prop} (f : Nat→Nat)
    (cap i : Nat) (hi : i≤cap)
    (fail : ∃ j, j<cap ∧ ¬lt (f (j+1)) (f j))
    (pass : ∀ j, j+1<i → lt (f (j+1)) (f j))
    (hnew : i=0 ∨ lt (f i) (f (i-1))) :
    i+1≤cap ∧ ∀ j, j+1<i+1 → lt (f (j+1)) (f j) := by
  have ext : ∀ j, j+1<i+1 → lt (f (j+1)) (f j) := by
    intro j hj
    by_cases h : j+1<i
    · exact pass j h
    · have eq : j+1=i := by omega
      rcases hnew with e | h
      · omega
      · rw [eq]
        have e : j=i-1 := by omega
        rwa [e]
  refine ⟨?_,ext⟩
  obtain ⟨j,hj,bad⟩ := fail
  apply Classical.byContradiction
  intro hn
  exact bad (ext j (by omega))

theorem update_invariant {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt)
    (tr : ∀ a b c, blt a b → blt b c → blt a c)
    (f : Nat→Nat) (s : State) (h : invariant D f s) :
    invariant D f (update D s (f (address D s))) := by
  cases s with
  | start =>
    simp only [update,address]
    cases hb : D.block (f D.n) with
    | none =>
      exact ⟨start_fail D f hb,Nat.zero_le _,by omega,by simp⟩
    | some b => exact ⟨rfl,b,hb,D.belowTop _ _ hb⟩
  | jump i x =>
    obtain ⟨e,b,hb,bt⟩ := h
    subst x
    simp only [update,hb]
    cases ha : D.block (f (address D (.jump i (f i)))) with
    | none =>
      exact ⟨jump_fail D tr f i b hb (by intro a eq;rw [ha] at eq;cases eq),
        Nat.zero_le _,by omega,by simp⟩
    | some a =>
      by_cases lower : blt a b
      · simp only [lower,ite_true]
        exact ⟨rfl,a,ha,D.belowTop _ _ ha⟩
      · simp only [lower,ite_false]
        exact ⟨jump_fail D tr f i b hb (by
          intro c eq
          rw [ha] at eq
          have e := Option.some.inj eq
          subst c
          exact lower),Nat.zero_le _,by omega,by simp⟩
  | scan cap i prev =>
    obtain ⟨fail,hi,pass,prevEq⟩ := h
    by_cases hz : i=0
    · subst i
      have e : prev=none := by simpa using prevEq
      subst prev
      have ext := scan_progress f cap 0 hi fail pass (Or.inl rfl)
      exact ⟨fail,ext.1,ext.2,by simp [address]⟩
    · have e : prev=some (f (i-1)) := by simpa [hz] using prevEq
      subst prev
      simp only [update,address]
      by_cases pass' : lt (f i) (f (i-1))
      · simp only [pass',ite_true,invariant]
        have ext := scan_progress f cap i hi fail pass (Or.inr pass')
        exact ⟨fail,ext.1,ext.2,by simp⟩
      · simp [pass',invariant]
        refine ⟨?_,?_⟩
        · have e : i-1+1=i := by omega
          simpa [e] using pass'
        · intro j hj
          exact pass j (by omega)
  | done i => exact h

theorem reached_invariant {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt)
    (tr : ∀ a b c, blt a b → blt b c → blt a c)
    (f : Nat→Nat) (t : (batchProblem lt).Transcript)
    (h : (batchProblem lt).Reachable (strategy D) f t) :
    invariant D f (control D t) := by
  induction h with
  | initial => trivial
  | @query t q ht hq ih =>
    rw [next_control D t hq f]
    exact update_invariant D tr f _ ih

theorem scan_cases {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (cap i : Nat) (prev : Option Nat) (y : Nat) :
    (∃ j, update D (.scan cap i prev) y=.done j) ∨
      update D (.scan cap i prev) y=.scan cap (i+1) (some y) := by
  cases prev with
  | none => exact Or.inr rfl
  | some x =>
    by_cases h : lt y x
    · exact Or.inr (by simp [update,h])
    · exact Or.inl ⟨i-1,by simp [update,h]⟩

theorem jump_cases {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (i x y : Nat) (b : A) (hb : D.block x=some b) :
    update D (.jump i x) y=.scan (address D (.jump i x)) 0 none ∨
    ∃ a, D.block y=some a ∧ blt a b ∧
      update D (.jump i x) y=.jump (address D (.jump i x)) y := by
  simp only [update,hb]
  cases h : D.block y with
  | none => exact Or.inl rfl
  | some a =>
    by_cases e : blt a b
    · exact Or.inr ⟨a,rfl,e,by simp [e]⟩
    · exact Or.inl (by simp [e])

theorem start_cases {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (y : Nat) :
    update D .start y=.scan D.n 0 none ∨
    ∃ b, D.block y=some b ∧ blt b D.top ∧ update D .start y=.jump D.n y := by
  simp only [update]
  cases h : D.block y with
  | none => exact Or.inl rfl
  | some b => exact Or.inr ⟨b,rfl,D.belowTop _ _ h,rfl⟩

theorem issue {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (f : Nat→Nat)
    (t : (batchProblem lt).Transcript) (s : State)
    (reach : (batchProblem lt).Reachable (strategy D) f t)
    (e : control D t=s) (l : live s) :
    ∃ u, (batchProblem lt).Reachable (strategy D) f u ∧
      (batchProblem lt).step (strategy D) u t ∧
      control D u=update D s (f (address D s)) := by
  have l' : live (control D t) := by rwa [e]
  have hq := req_of_live D t l'
  let q : (batchProblem lt).Request := one (address D (control D t))
  let u : (batchProblem lt).Transcript := t++[(q,(batchProblem lt).respond f q)]
  refine ⟨u,.query reach hq,⟨f,q,reach,hq,rfl⟩,?_⟩
  have c := next_control D t hq f
  simpa only [u,q,e] using c

theorem finish_scan {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt)
    (tr : ∀ a b c, blt a b → blt b c → blt a c) (f : Nat→Nat) :
    ∀ fuel cap i prev (t : (batchProblem lt).Transcript),
      cap+1-i=fuel →
      (batchProblem lt).Reachable (strategy D) f t →
      control D t=.scan cap i prev →
      ∃ u j, (batchProblem lt).Reachable (strategy D) f u ∧ strategy D u=.answer j := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro cap i prev t fe hr e
    have inv := reached_invariant D tr f t hr
    rw [e] at inv
    have hi : i≤cap := inv.2.1
    obtain ⟨u,hu,_,eu⟩ := issue D f t (.scan cap i prev) hr e trivial
    rcases scan_cases D cap i prev (f i) with ⟨j,hj⟩ | hj
    · exact ⟨u,j,hu,answer_of_done D u j (eu.trans hj)⟩
    · have hnext : cap+1-(i+1)<fuel := by omega
      exact ih _ hnext cap (i+1) (some (f i)) u rfl hu (eu.trans hj)

theorem finish_jump {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (wf : WellFounded blt)
    (tr : ∀ a b c, blt a b → blt b c → blt a c) (f : Nat→Nat) :
    ∀ b i x (t : (batchProblem lt).Transcript),
      D.block x=some b →
      (batchProblem lt).Reachable (strategy D) f t →
      control D t=.jump i x →
      ∃ u j, (batchProblem lt).Reachable (strategy D) f u ∧ strategy D u=.answer j := by
  intro b
  induction b using wf.induction with
  | h b ih =>
    intro i x t hb hr e
    obtain ⟨u,hu,_,eu⟩ := issue D f t (.jump i x) hr e trivial
    rcases jump_cases D i x (f (address D (.jump i x))) b hb with h | ⟨a,ha,ab,h⟩
    · exact finish_scan D tr f _ _ 0 none u rfl hu (eu.trans h)
    · exact ih a ab _ _ u ha hu (eu.trans h)

theorem correct {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt) (wf : WellFounded blt)
    (tr : ∀ a b c, blt a b → blt b c → blt a c) :
    (batchProblem lt).Correct (strategy D) := by
  intro f
  constructor
  · obtain ⟨u,hu,_,eu⟩ := issue D f [] .start .initial rfl trivial
    rcases start_cases D (f D.n) with h | ⟨b,hb,_,h⟩
    · exact finish_scan D tr f _ _ 0 none u rfl hu (eu.trans h)
    · exact finish_jump D wf tr f b _ _ u hb hu (eu.trans h)
  · intro t j ht h
    have e : control D t=.done j := by
      unfold strategy at h
      cases e : control D t <;> simp_all
      exact congrArg State.done (ReadingProblem.Action.answer.inj h)
    have inv := reached_invariant D tr f t ht
    rw [e] at inv
    exact inv.1

theorem first_output {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
    [DecidableRel lt] [DecidableRel blt]
    (D : BatchedUpper.BlockCopy A blt lt)
    (tr : ∀ a b c, blt a b → blt b c → blt a c) (f : Nat→Nat)
    (t : (batchProblem lt).Transcript) (i : Nat)
    (hr : (batchProblem lt).Reachable (strategy D) f t)
    (h : strategy D t=.answer i) :
    ¬lt (f (i+1)) (f i) ∧ ∀ j, j<i → lt (f (j+1)) (f j) := by
  have e : control D t=.done i := by
    unfold strategy at h
    cases e : control D t <;> simp_all
    exact ReadingProblem.Action.answer.inj h
  have inv := reached_invariant D tr f t hr
  rwa [e] at inv

universe rankU

section RankBound
variable {A : Type} {blt : A→A→Prop} {lt : Nat→Nat→Prop}
  [DecidableRel lt] [DecidableRel blt]
  (D : BatchedUpper.BlockCopy A blt lt)
  (tr : ∀ a b c, blt a b → blt b c → blt a c)
  {Rank : Type rankU} {le : Rank→Rank→Prop} {succ : Rank→Rank}
  {rank : (batchProblem lt).Transcript→Rank}
  (R : Capability.Calibration.RankRecursion ((batchProblem lt).step (strategy D)) le succ rank)
  (refl : ∀ a, le a a) (trans : ∀ a b c, le a b → le b c → le a c)
  (mono : ∀ a b, le a b → le (succ a) (succ b))
  (num : Nat→Rank) (zero : ∀ a, le (num 0) a) (stepEq : ∀ k, num (k+1)=succ (num k))

include R in
theorem rank_done (t : (batchProblem lt).Transcript) (i : Nat)
    (e : control D t=.done i) : le (rank t) (num 0) := by
  apply (R.exact _ _).mpr
  rintro u ⟨f,q,ht,hq,hu⟩
  rw [answer_of_done D t i e] at hq
  cases hq

include R tr trans mono zero stepEq in
theorem rank_scan :
    ∀ fuel cap i prev (t : (batchProblem lt).Transcript),
      cap+1-i=fuel →
      (∃ f, (batchProblem lt).Reachable (strategy D) f t) →
      control D t=.scan cap i prev → le (rank t) (num fuel) := by
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro cap i prev t fe hr e
    obtain ⟨f,ht⟩ := hr
    have inv := reached_invariant D tr f t ht
    rw [e] at inv
    have hi := inv.2.1
    have pos : 0<fuel := by omega
    have fuelEq : fuel=(fuel-1)+1 := by omega
    apply (R.exact _ _).mpr
    rintro u ⟨o,q,ho,hq,rfl⟩
    let u := t++[(q,(batchProblem lt).respond o q)]
    have hu : (batchProblem lt).Reachable (strategy D) o u := .query ho hq
    have eu := next_control D t hq o
    rw [e] at eu
    rcases scan_cases D cap i prev (o i) with ⟨j,hd⟩ | hs
    · have low := rank_done D R num u j (eu.trans hd)
      have bound := trans _ _ _ low (zero (num (fuel-1)))
      rw [fuelEq,stepEq]
      exact mono _ _ bound
    · have less : cap+1-(i+1)<fuel := by omega
      have bound := ih _ less cap (i+1) (some (o i)) u rfl ⟨o,hu⟩ (eu.trans hs)
      have e' : cap+1-(i+1)=fuel-1 := by omega
      rw [e'] at bound
      rw [fuelEq,stepEq]
      exact mono _ _ bound

include R tr trans mono zero stepEq in
theorem rank_bottom_jump (b : A) (bottom : ¬∃ a, blt a b)
    (i x : Nat) (t : (batchProblem lt).Transcript)
    (e : control D t=.jump i x) (hb : D.block x=some b) :
    le (rank t) (num (address D (.jump i x)+2)) := by
  apply (R.exact _ _).mpr
  rintro u ⟨o,q,hr,hq,rfl⟩
  let u := t++[(q,(batchProblem lt).respond o q)]
  have hu : (batchProblem lt).Reachable (strategy D) o u := .query hr hq
  have eu := next_control D t hq o
  rw [e] at eu
  rcases jump_cases D i x (o (address D (.jump i x))) b hb with hs | ⟨a,_,ab,_⟩
  · have h := rank_scan D tr R trans mono num zero stepEq (address D (.jump i x)+1) (address D (.jump i x)) 0 none u
      (by omega) ⟨o,hu⟩ (eu.trans hs)
    rw [show address D (.jump i x)+2=(address D (.jump i x)+1)+1 from by omega,stepEq]
    exact mono _ _ h
  · exact False.elim (bottom ⟨a,ab⟩)

include R tr refl trans mono zero stepEq in
theorem rank_upper
    (wf : WellFounded blt) (L : A→Rank)
    (eq : ∀ b, (∃ a, blt a b) → ∀ upper,
      le (L b) upper ↔ (∀ n, le (num n) upper) ∧
        ∀ a, blt a b → (∃ c, blt c a) → le (succ (L a)) upper)
    (nz : ∃ a, blt a D.top) :
    le (rank []) (L D.top) := by
  have remain : ∀ b, (∃ a, blt a b) →
      ∀ i x (t : (batchProblem lt).Transcript),
      control D t=.jump i x → D.block x=some b → le (rank t) (L b) := by
    intro b
    induction b using wf.induction with
    | h b ih =>
      intro bnz i x t e hb
      have cut := (eq b bnz (L b)).mp (refl _)
      apply (R.exact _ _).mpr
      rintro u ⟨o,q,hr,hq,rfl⟩
      let u := t++[(q,(batchProblem lt).respond o q)]
      have hu : (batchProblem lt).Reachable (strategy D) o u := .query hr hq
      have eu := next_control D t hq o
      rw [e] at eu
      let j := address D (.jump i x)
      rcases jump_cases D i x (o j) b hb with hs | ⟨a,ha,ab,hj⟩
      · have h := rank_scan D tr R trans mono num zero stepEq (j+1) j 0 none u
          (by omega) ⟨o,hu⟩ (eu.trans hs)
        exact trans _ _ _ (mono _ _ h) (by rw [←stepEq]; exact cut.1 (j+2))
      · by_cases anz : ∃ c, blt c a
        · exact trans _ _ _ (mono _ _ (ih a ab anz j (o j) u (eu.trans hj) ha)) (cut.2 a ab anz)
        · have h := rank_bottom_jump D tr R trans mono num zero stepEq a anz j (o j) u (eu.trans hj) ha
          exact trans _ _ _ (mono _ _ h)
            (by rw [←stepEq]; exact cut.1 _)
  have cut := (eq D.top nz (L D.top)).mp (refl _)
  apply (R.exact _ _).mpr
  rintro u ⟨o,q,hr,hq,rfl⟩
  let u : (batchProblem lt).Transcript := []++[(q,(batchProblem lt).respond o q)]
  have hu : (batchProblem lt).Reachable (strategy D) o u := .query hr hq
  have eu := next_control D [] hq o
  change control D u=update D .start (o D.n) at eu
  rcases start_cases D (o D.n) with hs | ⟨b,hb,atop,hj⟩
  · have h := rank_scan D tr R trans mono num zero stepEq (D.n+1) D.n 0 none u
      (by omega) ⟨o,hu⟩ (eu.trans hs)
    exact trans _ _ _ (mono _ _ h) (by rw [←stepEq]; exact cut.1 _)
  · by_cases bnz : ∃ a, blt a b
    · exact trans _ _ _ (mono _ _ (remain b bnz D.n (o D.n) u (eu.trans hj) hb)) (cut.2 b atop bnz)
    · have h := rank_bottom_jump D tr R trans mono num zero stepEq b bnz D.n (o D.n) u (eu.trans hj) hb
      exact trans _ _ _ (mono _ _ h) (by rw [←stepEq]; exact cut.1 _)
end RankBound

#print axioms rank_upper
#print axioms first_output
#print axioms correct
#print axioms reached_invariant
#print axioms single
end OrdinalAnalysis.SingleUpper
