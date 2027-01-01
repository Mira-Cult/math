import OrdinalAnalysisMathlib.RegisterSchedule
import OrdinalAnalysisAdaptersGroundReader436.TupleRanks

/-!
# Lower bounds for the actual scheduled tree

Search terms · lexicographic tuple | first failure | scheduled query rank |
countdown-instruction tree | private work | batch lower bound | register programs

In §4 of the ground-script compiler, the lower bound has to survive
scheduling and early exits. Here we retain just the fresh reads of an
installed tree, interpreted as singleton requests in the independent
batch game. Private instructions are executed between requests. Thus the
bound applies even to schedules that query out of order, provided their
returned indices witness a failure on every input stream. The general
batch bound loses a power of ω at finite dimensions. It still gives the
exact supremum over all dimensions.
-/
set_option autoImplicit false
namespace Ground.Scheduled.Ranks
open Ordinal OrdinalAnalysis OrdinalAnalysis.ReadingAdversary
open OrdinalAnalysisMathlib.ReadingRanks Ground.Cache

variable {A : Type} (r : Nat → Nat → Prop)

def action : Tree A → (batchProblem r).Action
  | .ret _ => .answer (0 : Nat)
  | .fail a => .answer a.index
  | .paid _ t => action t
  | .fresh i _ => .request (Chronological.one i)

def feed (n : Nat) : Tree A → Tree A
  | .paid _ t => feed n t
  | .fresh _ g => g n
  | x => x

def cursor (p : Tree A) (u : (batchProblem r).Transcript) : Tree A :=
  u.foldl (fun t x => feed (x.2.headD 0) t) p

def policy (p : Tree A) : (batchProblem r).Strategy :=
  fun u => action r (cursor r p u)

theorem feed_result {t : Tree A} (f : Stream) {q : Batch}
    (h : action r t = .request q) :
    (feed (((batchProblem r).respond f q).headD 0) t).result f = t.result f := by
  induction t with
  | ret | fail => cases h
  | paid _ _ ih => exact ih h
  | fresh i g =>
    cases h
    rfl

theorem cursor_append (p : Tree A) (u : (batchProblem r).Transcript)
    (q : (batchProblem r).Request) (d : (batchProblem r).Reply) :
    cursor r p (u ++ [(q,d)]) = feed (d.headD 0) (cursor r p u) := by
  simp [cursor]

theorem cursor_result {p : Tree A} {u : (batchProblem r).Transcript} {f : Stream}
    (h : (batchProblem r).Reachable (policy r p) f u) :
    (cursor r p u).result f = p.result f := by
  induction h with
  | initial => rfl
  | query _ hq ih =>
    rw [cursor_append,feed_result r _ hq,ih]

theorem terminates (p : Tree A) (f : Stream) :
    ∃ u a, (batchProblem r).Reachable (policy r p) f u ∧ policy r p u = .answer a := by
  let Good := ∃ u a, (batchProblem r).Reachable (policy r p) f u ∧ policy r p u = .answer a
  have aux : ∀ (t : Tree A) (u : (batchProblem r).Transcript),
      (batchProblem r).Reachable (policy r p) f u →
      policy r p u = action r t →
      (∀ n, feed n (cursor r p u) = feed n t) → Good := by
    intro t
    induction t with
    | ret x => exact fun u hu he _ => ⟨u,(0 : Nat),hu,he⟩
    | fail a => exact fun u hu he _ => ⟨u,a.index,hu,he⟩
    | paid n t ih => exact ih
    | fresh i g ih =>
      intro u hu he hf
      let q : (batchProblem r).Request := Chronological.one i
      have hq : policy r p u = .request q := he
      have hc : cursor r p (u ++ [(q,
          (batchProblem r).respond f q)]) = g (f i) := by
        rw [cursor_append,hf]
        rfl
      exact ih (f i) _ (.query hu hq) (congrArg (action r) hc) (fun n => congrArg (feed n) hc)
  exact aux p [] .initial rfl (fun _ => rfl)

/-- Require genuine exit on all streams. No correctness claim is inferred
from the fallback action on a normal return. -/
def Solves (p : Tree A) :=
  ∀ f : Stream, ∃ a, p.result f = .error a ∧ ¬ r (f (a.index+1)) (f a.index)

theorem correct {p : Tree A} (h : Solves r p) : (batchProblem r).Correct (policy r p) := by
  intro f
  refine ⟨terminates r p f, ?_⟩
  intro u i hu ha
  obtain ⟨a,hr,hf⟩ := h f
  have eq := (cursor_result r hu).trans hr
  have aux : ∀ t : Tree A, t.result f = .error a → action r t = .answer i → i = a.index := by
    intro t
    induction t with
    | ret => intro h; cases h
    | fail b => intro e d; cases e; cases d; rfl
    | paid _ _ ih => exact ih
    | fresh => intro _ h; cases h
  rw [aux _ eq ha]
  exact hf

/-- A reply in the game is realized by genuine paid moves followed by a
fresh instruction. Keeping the annotation in the witness prevents the
rank comparison from using a different continuation. -/
theorem feed_drop (t : Tree A) {q : Batch} (h : action r t = .request q)
    (n : Nat) (b : Board A) (ht : b.tree = t) :
    ∃ c : Board A, c.tree = feed n t ∧
      (Board.schedule A).promptRank c < (Board.schedule A).promptRank b := by
  induction t generalizing b with
  | ret | fail => cases h
  | paid m p ih =>
    obtain ⟨a,ha,e⟩ := Board.realize (s := b) (f := fun _ => 0) (n := m) (t := p)
      (by rw [ht]; rfl)
    obtain ⟨c,hc,lt⟩ := ih h a ha
    have h' : (Board.schedule A).asks a b := ⟨_,e⟩
    exact ⟨c,hc,lt.trans (WellFounded.rank_lt_of_rel h')⟩
  | fresh i g =>
    obtain ⟨a,ha,e⟩ := Board.realize (s := b) (f := fun _ => n) (n := n) (t := g n)
      (by rw [ht]; rfl)
    have h' : (Board.schedule A).asks a b := ⟨_,e⟩
    exact ⟨a,ha,WellFounded.rank_lt_of_rel h'⟩

theorem upper (b : Board A) (h : Solves r b.tree) :
    strategyRank r (policy r b.tree) [] ≤ (Board.schedule A).promptRank b := by
  have ok := correct r h
  have aux : ∀ (u : (batchProblem r).Transcript) (s : Board A),
      s.tree = cursor r b.tree u →
      strategyRank r (policy r b.tree) u ≤ (Board.schedule A).promptRank s := by
    intro u
    induction u using (correct_wf ok).induction with
    | h u ih =>
      intro s hs
      apply ((exactStrategyRank r _ ok).exact u _).mpr
      intro t ht
      have edge := ht
      obtain ⟨f,q,_,hq,e⟩ := ht
      obtain ⟨c,hc,lt⟩ := feed_drop r _ hq (((batchProblem r).respond f q).headD 0) s hs
      apply Order.succ_le_iff.mpr
      exact lt_of_le_of_lt (ih t edge c (by rw [e,cursor_append]; exact hc)) lt
  exact aux [] b rfl

theorem lower [DecidableRel r] [IsWellOrder Nat r] (hinf : ω ≤ Ordinal.type r)
    (b : Board A) (h : Solves r b.tree) :
    1 + Ordinal.type r / ω ≤ (Board.schedule A).promptRank b := by
  rw [← allInfiniteBatchRank r hinf]
  exact le_trans ((allInfiniteBatchOptimality r hinf).lower _ (correct r h)) (upper r b h)

theorem dimensionLower (n : Nat) (b : Board A) (h : Solves (Tuple.before n) b.tree) :
    ω ^ (n : Ordinal) ≤ strategyRank (Tuple.before n) (policy (Tuple.before n) b.tree) [] := by
  have hinf : ω ≤ Ordinal.type (Tuple.before n) := by
    rw [Tuple.orderType]
    conv_lhs => rw [← opow_one ω]
    exact opow_le_opow_right omega0_pos (by exact_mod_cast Nat.succ_pos n)
  refine le_trans ?_ ((allInfiniteBatchOptimality _ hinf).lower _ (correct _ h))
  rw [allInfiniteBatchRank, Tuple.orderType]
  apply le_trans _ le_add_self
  rw [← mul_le_iff_le_div omega0_ne_zero, ← opow_one_add, ← Nat.cast_one, ← Nat.cast_add,
    Nat.add_comm]

noncomputable section

def prompt (b : Board A) := (Board.schedule A).promptRank b
def counted (b : Board A) (k : Nat) :=
  (Board.schedule A).rank (Countdown.Schedule.launch b k)

theorem prompt_counted (b : Board A) (k : Nat) : prompt b ≤ counted b k :=
  ((Board.schedule A).bounds (Countdown.Schedule.launch b k)).1

theorem counted_lt (b : Board A) (k : Nat) : counted b k < ω ^ ω :=
  lt_of_le_of_lt ((Board.schedule A).bounds _).2 ((Board.schedule A).bounded _)

/-- The family can have other members. There must be a correct installed
member for each tuple dimension. -/
theorem sharp {I : Type} (family : I → Board A) (value : I → Ordinal.{0})
    (bounded : ∀ i, value i < ω ^ ω)
    (covers : ∀ n, ∃ i, Solves (Tuple.before n) (family i).tree ∧
      strategyRank (Tuple.before n) (policy (Tuple.before n) (family i).tree) [] ≤ value i) :
    Capability.Calibration.SupremumCalibration (· ≤ ·) value (ω ^ ω) where
  exact a := by
    constructor
    · exact fun h i => (bounded i).le.trans h
    · intro h
      rw [← iSup_pow_natCast omega0_pos]
      apply Ordinal.iSup_le
      intro n
      obtain ⟨i,hi,hl⟩ := covers n
      rw [← opow_natCast]
      exact (dimensionLower n _ hi).trans (hl.trans (h i))

theorem promptCalibration {I : Type} (family : I → Board A)
    (covers : ∀ n, ∃ i, Solves (Tuple.before n) (family i).tree) :
    Capability.Calibration.SupremumCalibration (· ≤ ·)
      (fun i => prompt (family i)) (ω ^ ω) := by
  apply sharp family _ (fun i => lt_of_le_of_lt (prompt_counted _ 0) (counted_lt _ 0))
  intro n
  obtain ⟨i,hi⟩ := covers n
  exact ⟨i,hi,upper _ _ hi⟩

theorem countedCalibration {I : Type} (family : I → Board A)
    (covers : ∀ n, ∃ i, Solves (Tuple.before n) (family i).tree) (startup : I → Nat) :
    Capability.Calibration.SupremumCalibration (· ≤ ·)
      (fun i => counted (family i) (startup i)) (ω ^ ω) := by
  apply sharp family _ (fun _ => counted_lt _ _)
  intro n
  obtain ⟨i,hi⟩ := covers n
  exact ⟨i,hi,(upper _ _ hi).trans (prompt_counted _ _)⟩

open Aperture.Bridge

theorem launch_solves (p : PR 2) (c : Code 0) (h : Total (test p) c) :
    Solves (Cache.edge (test p)) (launch p c).tree := by
  intro f
  obtain ⟨m,hm,first⟩ := h f
  exact ⟨_,(launch_run _ _ _ _).mpr hm,first.2⟩

def tupleBoard (n : Nat) := launch (Tuple.predicate n) (Tuple.reader n)

theorem tupleSolves (n : Nat) : Solves (Tuple.before n) (tupleBoard n).tree :=
  launch_solves _ _ (Tuple.total n)

theorem tuplePrompts :
    Capability.Calibration.SupremumCalibration (· ≤ ·)
      (fun n => prompt (tupleBoard n)) (ω ^ ω) :=
  promptCalibration tupleBoard (fun n => ⟨n,tupleSolves n⟩)

theorem tupleCountdown (startup : Nat → Nat) :
    Capability.Calibration.SupremumCalibration (· ≤ ·)
      (fun n => counted (tupleBoard n) (startup n)) (ω ^ ω) :=
  countedCalibration tupleBoard (fun n => ⟨n,tupleSolves n⟩) startup

/-- This rank is defined on the actual transcript tree of fresh requests,
including only edges from reachable transcripts on consistent streams. -/
def tupleFresh (n : Nat) :=
  strategyRank (Tuple.before n) (policy (Tuple.before n) (tupleBoard n).tree) []

theorem tupleQueries :
    Capability.Calibration.SupremumCalibration (· ≤ ·) tupleFresh (ω ^ ω) :=
  sharp tupleBoard tupleFresh (fun n => lt_of_le_of_lt
    ((upper _ _ (tupleSolves n)).trans (prompt_counted _ 0)) (counted_lt _ 0))
    (fun n => ⟨n,tupleSolves n,le_rfl⟩)

/-! ## Transfer to successful compilations

The tuple readers above were compiled directly from endpoint programs.
A compiler from Hilbert proofs may extract entirely different programs.
It suffices to have both a source proof and a successful first pass at
each tuple dimension. The weaker condition below makes sense even before
the pass has been proved total on all accepted proofs.
-/

structure Installed (wkl : Bool) (pass : Source.Pass) where
  input : Source.Input
  program : Source.Program
  compiled : Source.compile wkl pass input = some program

variable {wkl : Bool} {pass : Source.Pass}

def Installed.board (i : Installed wkl pass) := launch i.program.1 i.program.2

def Installed.fresh (i : Installed wkl pass) :=
  let rel := Cache.edge (test i.program.1)
  strategyRank rel (policy rel i.board.tree) []

theorem Installed.solves (i : Installed wkl pass) :
    Solves (Cache.edge (test i.program.1)) i.board.tree :=
  launch_solves _ _ (Source.output _ _ _ _ i.compiled).2.2

theorem Installed.bounds (i : Installed wkl pass) (startup : Nat) :
    i.fresh ≤ prompt i.board ∧ prompt i.board ≤ counted i.board startup ∧
      counted i.board startup < ω ^ ω :=
  ⟨upper _ _ i.solves, prompt_counted _ _, counted_lt _ _⟩

def TupleCoverage (wkl : Bool) (pass : Source.Pass) :=
  ∀ n, ∃ i : Installed wkl pass, i.program.1 = Tuple.predicate n

theorem tupleCoverage (wkl : Bool)
    (supply : ∀ n, ∃ pf, Source.check wkl (Tuple.predicate n, pf) = true)
    (pass : Source.Pass) (coverage : Source.Covers wkl pass) : TupleCoverage wkl pass := by
  intro n
  obtain ⟨pf,hp⟩ := supply n
  have a := (Source.exact _ _).mp hp
  obtain ⟨code, hc⟩ := Option.isSome_iff_exists.mp
    (((Source.domain_iff _ _).mpr coverage _) |>.mpr a)
  exact ⟨⟨_,code,hc⟩,(Source.output _ _ _ _ hc).2.1⟩

theorem installedQueries (cover : TupleCoverage wkl pass) :
    Capability.Calibration.SupremumCalibration (· ≤ ·)
      (Installed.fresh (wkl := wkl) (pass := pass)) (ω ^ ω) := by
  apply sharp Installed.board
  · intro i
    obtain ⟨h,b,u⟩ := i.bounds 0
    exact lt_of_le_of_lt (h.trans b) u
  · intro n
    obtain ⟨i,hi⟩ := cover n
    have h := i.solves
    rw [hi] at h
    refine ⟨i,h,?_⟩
    unfold Installed.fresh
    rw [hi]
    exact le_rfl

theorem installedCountdown (cover : TupleCoverage wkl pass)
    (startup : Installed wkl pass → Nat) :
    Capability.Calibration.SupremumCalibration (· ≤ ·)
      (fun i : Installed wkl pass => counted i.board (startup i)) (ω ^ ω) := by
  apply countedCalibration Installed.board _ startup
  intro n
  obtain ⟨i,hi⟩ := cover n
  have h := i.solves
  rw [hi] at h
  exact ⟨i,h⟩

end

/-! ## Exact chronological rank for the scheduled implementation

For the register reader there is more information than the general
batch-game bound. Use the chronological port invariant to recover the
whole game step relation directly from the fresh instructions. -/

open Aperture.Bridge

private theorem track_feed {t : Tree A} {out : A → Nat} {i : Nat}
    (ht : t.tracks out i) {q : Batch} (h : action r t = .request q) (n : Nat) :
    (feed n t).tracks out (i+1) := by
  induction t with
  | ret | fail => cases h
  | paid _ _ ih => exact ih ht h
  | fresh => exact ht.2 n

private theorem track_cursor {p : Tree A} {out : A → Nat} {f : Stream}
    (ht : p.tracks out 0) {u : (batchProblem r).Transcript}
    (hr : (batchProblem r).Reachable (policy r p) f u) :
    (cursor r p u).tracks out u.length := by
  induction hr with
  | initial => exact ht
  | query _ hq ih =>
    rw [cursor_append,List.length_append]
    exact track_feed r ih hq _

private theorem status {t : Tree A} {out : A → Nat} {i : Nat}
    (ht : t.tracks out i) {a : Answer} {f : Stream} (hr : t.result f = .error a) :
    i ≤ a.store.next ∧
      action r t = if i = a.store.next then .answer a.index
        else .request (Chronological.one i) := by
  induction t generalizing i with
  | ret => cases hr
  | fail z =>
    cases hr
    change a.store.next = i at ht
    exact ⟨ht.ge,by rw [ite_eq_left ht.symm]; rfl⟩
  | paid _ _ ih => exact ih ht hr
  | fresh j g ih =>
    have le := (ih (f j) (ht.2 (f j)) hr).1
    refine ⟨Nat.le_of_succ_le le,?_⟩
    rw [ite_eq_right (Nat.ne_of_lt le),action,ht.1]

private theorem agreed {p : PR 2} {c : Code 0} (h : Total (test p) c)
    {f : Stream} {u : History}
    (hp : (batchProblem (edge (test p))).Reachable
      (policy (edge (test p)) (launch p c).tree) f u)
    (hc : (Chronological.problem (edge (test p))).Reachable
      (Chronological.strategy (edge (test p))) f u) :
    policy (edge (test p)) (launch p c).tree u = Chronological.strategy (edge (test p)) u := by
  obtain ⟨m,hm,first⟩ := h f
  have ht := track_cursor _ (launch_tracks _ _) hp
  have hr := (cursor_result _ hp).trans ((launch_run ..).mpr hm)
  obtain ⟨le,act⟩ := status (edge (test p)) ht hr
  change u.length ≤ m+2 at le
  change policy (edge (test p)) (launch p c).tree u = if u.length = m+2 then .answer m
    else .request (Chronological.one u.length) at act
  rw [act]
  have can := Chronological.reachable_canonical _ hc
  conv_rhs => rw [can]
  generalize u.length = i at le ⊢
  match i with
  | 0 => rw [Chronological.start,ite_eq_right (by omega)]; rfl
  | 1 => rw [Chronological.first,ite_eq_right (by omega)]; rfl
  | i+2 =>
    rw [Chronological.later]
    by_cases eq : i=m
    · subst i
      rw [ite_eq_left rfl,ite_eq_right first.2]
      rfl
    · rw [ite_eq_right (by omega),ite_eq_left (first.1 _ (by omega))]
      rfl

private theorem byCommon (D : ReadingProblem) (S T : D.Strategy)
    (h : ∀ f u, D.Reachable S f u → D.Reachable T f u → S u = T u) :
    D.step S = D.step T := by
  have equivalent (f : D.Oracle) (u : D.Transcript) : D.Reachable S f u ↔ D.Reachable T f u := by
    constructor
    · intro a
      induction a with
      | initial => exact .initial
      | query e ask ih => exact .query ih ((h _ _ e ih).symm.trans ask)
    · intro a
      induction a with
      | initial => exact .initial
      | query e ask ih => exact .query ih ((h _ _ ih e).trans ask)
  funext t u
  apply propext
  constructor
  · rintro ⟨f,q,a,b,c⟩
    have d := (equivalent f u).mp a
    exact ⟨f,q,d,(h _ _ a d).symm.trans b,c⟩
  · rintro ⟨f,q,a,b,c⟩
    have d := (equivalent f u).mpr a
    exact ⟨f,q,d,(h _ _ d a).trans b,c⟩

theorem exactQueryStep (p : PR 2) (c : Code 0) (h : Total (test p) c) :
    (batchProblem (edge (test p))).step (policy (edge (test p)) (launch p c).tree) =
      Cache.queryStep (test p) c := by
  rw [Cache.queryStep_eq h]
  exact byCommon (batchProblem (edge (test p))) _ _ (fun _ _ hp hc => agreed h hp hc)

private theorem ranks_eq {s t : History → History → Prop}
    [WellFounded s] [WellFounded t] (e : s = t) :
    WellFounded.rank s [] = WellFounded.rank t [] := by
  cases e
  rfl

theorem tupleFresh_eq (n : Nat) :
    tupleFresh n = ω ^ ((n+1 : Nat) : Ordinal.{0}) := by
  unfold tupleFresh
  rw [strategyRank_actual _ _ (correct _ (tupleSolves n)), ← Tuple.rank]
  exact @ranks_eq _ _ (correct_wf (correct _ (tupleSolves n))) (Tuple.queryWF n)
    ((exactQueryStep _ _ (Tuple.total n)).trans (Tuple.observed n))

end Ground.Scheduled.Ranks
