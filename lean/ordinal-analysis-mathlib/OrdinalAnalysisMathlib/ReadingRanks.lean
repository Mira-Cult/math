import Mathlib.SetTheory.Ordinal.Rank
import OrdinalAnalysis.ReadingAdversary
import OrdinalAnalysis.Chronological
import OrdinalAnalysis.PrivateWork
import OrdinalAnalysis.FinitePosition
import OrdinalAnalysis.BatchedUpper
import OrdinalAnalysis.Capability.Strategy

set_option autoImplicit false
namespace OrdinalAnalysisMathlib.ReadingRanks
open OrdinalAnalysis
open Ordinal

universe u

/-- Actual ordinal rank satisfies the interface, without a supplied rank. -/
theorem rankRecursion {S : Type u} (r : S → S → Prop) [WellFounded r] :
    Capability.Calibration.RankRecursion r (· ≤ ·) Order.succ (WellFounded.rank r) := by
  constructor
  intro s a
  rw [WellFounded.rank_eq r s, Ordinal.iSup_le_iff]
  constructor
  · intro h t ht
    exact h ⟨t,ht⟩
  · intro h t
    exact h t.val t.property

theorem advance_eq {a : Ordinal.{u}} (k : Nat) :
    PrivateWork.advance Order.succ k a = a + (k : Ordinal.{u}) := by
  induction k with
  | zero => simp [PrivateWork.advance]
  | succ k ih =>
    change Order.succ (PrivateWork.advance Order.succ k a) = _
    rw [ih, Order.succ_eq_add_one, Nat.cast_succ, add_assoc]

theorem advance_omega_le (a : Ordinal.{u}) (k : Nat) :
    PrivateWork.advance Order.succ k (Ordinal.omega0 * a) ≤ Ordinal.omega0 * Order.succ a := by
  rw [advance_eq, Ordinal.mul_succ]
  exact add_le_add_right (Ordinal.natCast_lt_omega0 k).le _

/-- Article 5 finite private work, for all well-founded child relations. -/
theorem privateBounds {S : Type u} (r : S → S → Prop) (delay : S → S → Nat)
    [h : WellFounded r] (s : S) :
    let : WellFounded (PrivateWork.Step r delay) := PrivateWork.wf h delay
    WellFounded.rank r s ≤ WellFounded.rank (PrivateWork.Step r delay) (s,0) ∧
      ∀ k, WellFounded.rank (PrivateWork.Step r delay) (s,k) ≤
        Ordinal.omega0 * WellFounded.rank r s + (k : Ordinal.{u}) := by
  let : WellFounded (PrivateWork.Step r delay) := PrivateWork.wf h delay
  have bounds := PrivateWork.rank_bounds (rankRecursion r)
    (rankRecursion (PrivateWork.Step r delay)) h
    (fun _ => le_rfl) (fun _ _ _ => le_trans)
    (fun _ => Order.le_succ _) (fun _ _ => Order.succ_le_succ)
    (fun a => Ordinal.omega0 * a)
    (fun _ _ hab => mul_le_mul_right hab _) advance_omega_le s
  refine ⟨bounds.1,fun k => ?_⟩
  simpa only [advance_eq] using bounds.2 k

theorem privateDelay {S : Type u} (r : S → S → Prop) (delay : S → S → Nat)
    [h : WellFounded r] (s : S) (k : Nat) :
    let : WellFounded (PrivateWork.Step r delay) := PrivateWork.wf h delay
    WellFounded.rank (PrivateWork.Step r delay) (s,k) =
      WellFounded.rank (PrivateWork.Step r delay) (s,0) + (k : Ordinal.{u}) := by
  let : WellFounded (PrivateWork.Step r delay) := PrivateWork.wf h delay
  have e := PrivateWork.exact_delay (rankRecursion (PrivateWork.Step r delay))
    (fun _ => le_rfl) (fun _ _ _ => le_trans)
    (fun _ _ => Order.succ_le_succ) s k
  simpa only [advance_eq] using le_antisymm e.forward e.backward

theorem privateAbsorption {S : Type u} (r : S → S → Prop) (delay : S → S → Nat)
    [h : WellFounded r] (s : S)
    (absorb : Ordinal.omega0 * WellFounded.rank r s = WellFounded.rank r s) :
    let : WellFounded (PrivateWork.Step r delay) := PrivateWork.wf h delay
    WellFounded.rank (PrivateWork.Step r delay) (s,0) = WellFounded.rank r s := by
  let : WellFounded (PrivateWork.Step r delay) := PrivateWork.wf h delay
  have bounds := privateBounds r delay s
  apply le_antisymm _ bounds.1
  simpa [absorb] using bounds.2 0

/-- Cut equation of the rank remaining after the oracle's last committed reply. -/
theorem posPlusCut {A : Type} (r : A → A → Prop) [IsWellOrder A r] (x : A)
    (a : Ordinal.{0}) :
    1 + Ordinal.typein r x ≤ a ↔
    Order.succ (0 : Ordinal.{0}) ≤ a ∧
      ∀ y, r y x → Order.succ (1 + Ordinal.typein r y) ≤ a := by
  let : WellFounded r := IsWellOrder.wf
  constructor
  · intro h
    refine ⟨?_,fun y hy => ?_⟩
    · exact le_trans (by simp [Order.succ_eq_add_one]) h
    · apply le_trans _ h
      rw [Order.succ_le_iff]
      exact add_lt_add_right ((Ordinal.typein_lt_typein r).mpr hy) _
  · intro h
    by_cases h0 : Ordinal.typein r x = 0
    · simpa [h0,Order.succ_eq_add_one] using h.1
    · have hn : Nonempty {y // r y x} := by
        have hx : 0 < Ordinal.typein r x := lt_of_le_of_ne (show (0 : Ordinal.{0}) ≤ Ordinal.typein r x from zero_le) (Ne.symm h0)
        obtain ⟨y,hy⟩ := Ordinal.typein_surj r (lt_trans hx (Ordinal.typein_lt_type r x))
        exact ⟨⟨y,(Ordinal.typein_lt_typein r).mp (by simpa [hy] using hx)⟩⟩
      let := hn
      have he : Ordinal.typein r x =
          ⨆ y : {y // r y x}, Order.succ (Ordinal.typein r y) := by
        simpa only [WellFounded.rank_eq_typein] using WellFounded.rank_eq r x
      rw [he, Ordinal.add_iSup, Ordinal.iSup_le_iff]
      intro y
      simpa only [Order.succ_eq_add_one,add_assoc] using h.2 y.val y.property

theorem launchCut (r : Nat → Nat → Prop) [IsWellOrder Nat r]
    (h : Ordinal.omega0 ≤ Ordinal.type r) (a : Ordinal.{0}) :
    Ordinal.type r ≤ a ↔ ∀ x, Order.succ (1 + Ordinal.typein r x) ≤ a := by
  have hs : Ordinal.type r = ⨆ x : Nat, Order.succ (Ordinal.typein r x) := by
    apply le_antisymm
    · by_contra! bad
      obtain ⟨x,hx⟩ := Ordinal.typein_surj r bad
      have hil := Ordinal.le_iSup (fun x : Nat => Order.succ (Ordinal.typein r x)) x
      rw [hx] at hil
      exact (not_le_of_gt (Order.lt_succ _)) hil
    · apply Ordinal.iSup_le
      intro x
      exact Order.succ_le_iff.mpr (Ordinal.typein_lt_type r x)
  have he : Ordinal.type r = ⨆ x : Nat, Order.succ (1 + Ordinal.typein r x) := by
    calc
      Ordinal.type r = 1 + Ordinal.type r := (Ordinal.one_add_of_omega0_le h).symm
      _ = 1 + ⨆ x : Nat, Order.succ (Ordinal.typein r x) := by rw [← hs]
      _ = _ := by
        rw [Ordinal.add_iSup]
        simp only [Order.succ_eq_add_one,add_assoc]
  rw [he,Ordinal.iSup_le_iff]

/-- Article 5 chronology: actual singleton-reading tree has rank the independently given infinite order type. -/
theorem chronological (r : Nat → Nat → Prop) [DecidableRel r] [IsWellOrder Nat r]
    (h : Ordinal.omega0 ≤ Ordinal.type r) :
    let : WellFounded ((Chronological.problem r).step (Chronological.strategy r)) :=
      ReadingAdversary.correct_wf (Chronological.correct r IsWellOrder.wf)
    WellFounded.rank ((Chronological.problem r).step (Chronological.strategy r)) [] = Ordinal.type r := by
  let : WellFounded ((Chronological.problem r).step (Chronological.strategy r)) :=
    ReadingAdversary.correct_wf (Chronological.correct r IsWellOrder.wf)
  have eq := Chronological.launch_rank r IsWellOrder.wf (fun x hx =>
      (irrefl x : ¬ r x x) hx)
    (fun a b : Ordinal.{0} => a ≤ b) Order.succ 0 _ (rankRecursion _) (fun _ => zero_le)
    (fun _ => le_rfl) (fun _ _ _ => le_trans) (fun _ _ => Order.succ_le_succ)
    (fun x => 1 + Ordinal.typein r x) (Ordinal.type r)
    (posPlusCut r) (launchCut r h)
  exact le_antisymm eq.forward eq.backward

/-- An actual increasing infinite row forces two rounds for every correct
nonempty batch strategy, independently of the presentation's arithmetic. -/
theorem batchTwoLower {r : Nat → Nat → Prop}
    (S : (ReadingAdversary.batchProblem r).Strategy)
    (H : (ReadingAdversary.batchProblem r).Correct S)
    (row : Nat → Nat) (inc : ∀ i j, i < j → r (row i) (row j)) :
    letI : WellFounded ((ReadingAdversary.batchProblem r).step S) :=
      ReadingAdversary.correct_wf H
    (2 : Ordinal.{0}) ≤ WellFounded.rank ((ReadingAdversary.batchProblem r).step S) [] := by
  let : WellFounded ((ReadingAdversary.batchProblem r).step S) :=
    ReadingAdversary.correct_wf H
  let p : ReadingAdversary.Prefix r := ⟨0,fun _ => 0,by simp⟩
  obtain ⟨u,v,hu,hv⟩ := ReadingAdversary.force_two_from_row p S H row inc
    (by intro h; change 0 < 0 at h; omega) (f := p.value) (fun _ _ => rfl) .initial
    (by simp [ReadingAdversary.Within])
  have R := rankRecursion ((ReadingAdversary.batchProblem r).step S)
  have h1 := (R.exact u _).mp le_rfl v hv
  have h2 := (R.exact [] _).mp le_rfl u hu
  have h0 : (0 : Ordinal.{0}) ≤ WellFounded.rank ((ReadingAdversary.batchProblem r).step S) v := zero_le
  have low := le_trans (Order.succ_le_succ (le_trans (Order.succ_le_succ h0) h1)) h2
  simpa only [Order.succ_eq_add_one, zero_add, one_add_one_eq_two] using low

/-- Two-round optimum on a copy with an actual omega row, when a numerical
bound on finite predecessor positions is available. -/
theorem finitePositionExact {r : Nat → Nat → Prop} [DecidableRel r]
    (D : FinitePosition.OmegaCopy r) (b : Nat → Nat)
    (bound : ∀ x, x ≠ D.top → D.position x ≤ b x)
    (row : Nat → Nat) (inc : ∀ i j, i < j → r (row i) (row j)) :
    letI : WellFounded ((FinitePosition.problem r).step (FinitePosition.strategy r b)) :=
      ReadingAdversary.correct_wf (FinitePosition.correct D b bound)
    WellFounded.rank ((FinitePosition.problem r).step (FinitePosition.strategy r b)) [] = (2 : Ordinal.{0}) := by
  let : WellFounded ((FinitePosition.problem r).step (FinitePosition.strategy r b)) :=
    ReadingAdversary.correct_wf (FinitePosition.correct D b bound)
  apply le_antisymm
  · have upper := FinitePosition.rank_upper r b
      (fun a c : Ordinal.{0} => a ≤ c) Order.succ 0 _
      (rankRecursion _) (fun _ _ => Order.succ_le_succ)
    simpa only [Order.succ_eq_add_one, zero_add, one_add_one_eq_two] using upper
  · exact batchTwoLower (FinitePosition.strategy r b) (FinitePosition.correct D b bound) row inc

/-- Exact ordinal upper cut for positive block coordinate (1+\delta);
its zero predecessor contributes the forced initial two rounds. -/
theorem blockCut {A : Type} (r : A → A → Prop) [IsWellOrder A r]
    (x : A) (nz : ∃ y, r y x) (a : Ordinal.{0}) :
    1 + Ordinal.typein r x ≤ a ↔
    Order.succ (Order.succ (0 : Ordinal.{0})) ≤ a ∧
      ∀ y, r y x → (∃ z, r z y) → Order.succ (1 + Ordinal.typein r y) ≤ a := by
  rw [posPlusCut r x a]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := nz
    refine ⟨?_,fun y hy _ => h.2 y hy⟩
    apply le_trans _ (h.2 y hy)
    apply Order.succ_le_succ
    simp [Order.succ_eq_add_one]
  · intro h
    refine ⟨le_trans (Order.le_succ _) h.1,?_⟩
    intro y hy
    by_cases nz' : ∃ z, r z y
    · exact h.2 y hy nz'
    · have zero : Ordinal.typein r y = 0 := by
        by_contra n
        have hp : 0 < Ordinal.typein r y :=
          lt_of_le_of_ne (show (0 : Ordinal.{0}) ≤ Ordinal.typein r y from zero_le) (Ne.symm n)
        obtain ⟨z,hz⟩ := Ordinal.typein_surj r (lt_trans hp (Ordinal.typein_lt_type r y))
        exact nz' ⟨z,(Ordinal.typein_lt_typein r).mp (by simpa [hz] using hp)⟩
      simpa only [zero,add_zero,Order.succ_eq_add_one,zero_add] using h.1

/-- Full block adversary lower bound, in actual ordinal ranks, at the
initial transcript.  The supplied rows are indexed by the proper
predecessors of a distinguished final block, so no row above the
original order is assumed. -/
theorem batchBlockLower {A : Type} {r : Nat → Nat → Prop}
    (bLt : A → A → Prop) [IsWellOrder A bLt]
    (top : A) (nz : ∃ x, bLt x top)
    (row : A → Nat → Nat)
    (inc : ∀ b, bLt b top → ∀ i j, i < j → r (row b i) (row b j))
    (cross : ∀ a b, bLt a b → bLt b top → ∀ i j, r (row a i) (row b j))
    (S : (ReadingAdversary.batchProblem r).Strategy)
    (H : (ReadingAdversary.batchProblem r).Correct S) :
    letI : WellFounded ((ReadingAdversary.batchProblem r).step S) :=
      ReadingAdversary.correct_wf H
    1 + Ordinal.typein bLt top ≤ WellFounded.rank ((ReadingAdversary.batchProblem r).step S) [] := by
  let : WellFounded ((ReadingAdversary.batchProblem r).step S) :=
    ReadingAdversary.correct_wf H
  let p : ReadingAdversary.Prefix r := ⟨0,fun _ => 0,by simp⟩
  exact ReadingAdversary.block_lower_below bLt IsWellOrder.wf top
    (fun a b c => IsTrans.trans a b c) row inc cross S H
    (fun a c : Ordinal.{0} => a ≤ c) Order.succ 0 _ (rankRecursion _)
    (fun _ => le_rfl) (fun _ _ _ => le_trans) (fun _ _ => Order.succ_le_succ)
    (fun _ => zero_le) (fun b => 1 + Ordinal.typein bLt b)
    (blockCut bLt) top (Or.inl rfl) nz p p.value []
    (fun _ _ => rfl) .initial (by simp [ReadingAdversary.Within])
    (by intro a ha h; change 0 < 0 at h; omega)

/-- The actual contiguous batch reader attains the lower bound on any
presentation supplied its true block coordinates and row witnesses. -/
theorem batchExact {A : Type} {r : Nat → Nat → Prop} [DecidableRel r]
    (bLt : A → A → Prop) [IsWellOrder A bLt]
    (D : BatchedUpper.BlockCopy A bLt r) (nz : ∃ x, bLt x D.top)
    (row : A → Nat → Nat)
    (inc : ∀ b, bLt b D.top → ∀ i j, i < j → r (row b i) (row b j))
    (cross : ∀ a b, bLt a b → bLt b D.top → ∀ i j, r (row a i) (row b j)) :
    letI : WellFounded ((BatchedUpper.problem r).step (BatchedUpper.strategy D)) :=
      ReadingAdversary.correct_wf (BatchedUpper.correct D IsWellOrder.wf
        (fun a b c => IsTrans.trans a b c))
    WellFounded.rank ((BatchedUpper.problem r).step (BatchedUpper.strategy D)) [] =
      1 + Ordinal.typein bLt D.top := by
  let : WellFounded ((BatchedUpper.problem r).step (BatchedUpper.strategy D)) :=
    ReadingAdversary.correct_wf (BatchedUpper.correct D IsWellOrder.wf
      (fun a b c => IsTrans.trans a b c))
  apply le_antisymm
  · exact BatchedUpper.rank_upper D IsWellOrder.wf
      (fun a b c => IsTrans.trans a b c) (fun a c : Ordinal.{0} => a ≤ c)
      Order.succ 0 _ (rankRecursion _) (fun _ => le_rfl)
      (fun _ _ _ => le_trans) (fun _ _ => Order.succ_le_succ)
      (fun b => 1+Ordinal.typein bLt b) (posPlusCut bLt)
  · exact batchBlockLower bLt D.top nz row inc cross (BatchedUpper.strategy D)
      (BatchedUpper.correct D IsWellOrder.wf (fun a b c => IsTrans.trans a b c))

/-- Explicit neutral capability witness for all correct deterministic
nonempty-batch strategies on every numerical relation. -/
theorem allCorrectTreesWF (r : Nat → Nat → Prop) :
    Capability.Strategy.AllCorrectStrategyTreesWF (ReadingAdversary.batchProblem r) :=
  fun _ H => ReadingAdversary.correct_wf H

/-- Total rank assignment for the capability interface. For incorrect
strategies the value zero is immaterial; correctness always selects the
genuine WellFounded.rank, not an arbitrary witness. -/
noncomputable def strategyRank (r : Nat → Nat → Prop)
    (S : (ReadingAdversary.batchProblem r).Strategy)
    (t : (ReadingAdversary.batchProblem r).Transcript) : Ordinal.{0} :=
  by
    classical
    exact if h : (ReadingAdversary.batchProblem r).Correct S then
      @WellFounded.rank _ ((ReadingAdversary.batchProblem r).step S)
        (ReadingAdversary.correct_wf h) t
    else 0

theorem strategyRank_actual (r : Nat → Nat → Prop)
    (S : (ReadingAdversary.batchProblem r).Strategy)
    (h : (ReadingAdversary.batchProblem r).Correct S)
    (t : (ReadingAdversary.batchProblem r).Transcript) :
    strategyRank r S t =
      @WellFounded.rank _ ((ReadingAdversary.batchProblem r).step S)
        (ReadingAdversary.correct_wf h) t := by
  classical
  simp [strategyRank,h]

theorem exactStrategyRank (r : Nat → Nat → Prop) :
    Capability.Strategy.ExactStrategyRankRecursion (ReadingAdversary.batchProblem r)
      (· ≤ ·) Order.succ (strategyRank r) := by
  intro S h
  let : WellFounded ((ReadingAdversary.batchProblem r).step S) := ReadingAdversary.correct_wf h
  constructor
  intro t a
  simp only [strategyRank_actual r S h]
  exact (rankRecursion _).exact _ _

theorem strategyRanks (r : Nat → Nat → Prop) :
    Capability.Strategy.StrategyRanks (ReadingAdversary.batchProblem r)
      (· ≤ ·) Order.succ (strategyRank r) :=
  ⟨allCorrectTreesWF r, exactStrategyRank r⟩

theorem batchTerminates {A : Type} {r : Nat → Nat → Prop} [DecidableRel r]
    (bLt : A → A → Prop) [IsWellOrder A bLt]
    (D : BatchedUpper.BlockCopy A bLt r) :
    Capability.Strategy.StrategyTerminates (ReadingAdversary.batchProblem r) (BatchedUpper.strategy D) :=
  Capability.Strategy.termination_ofStrategyCorrect
    (BatchedUpper.correct D IsWellOrder.wf (fun a b c => IsTrans.trans a b c))

theorem batchAnswersCorrectly {A : Type} {r : Nat → Nat → Prop} [DecidableRel r]
    (bLt : A → A → Prop) [IsWellOrder A bLt]
    (D : BatchedUpper.BlockCopy A bLt r) :
    Capability.Strategy.StrategyAnswersCorrectly (ReadingAdversary.batchProblem r) (BatchedUpper.strategy D) :=
  Capability.Strategy.answers_ofStrategyCorrect
    (BatchedUpper.correct D IsWellOrder.wf (fun a b c => IsTrans.trans a b c))

/-- Exact capability instance for batch optimality when the independent
order's full block coordinates are provided. First-failure correctness
is separately established by BatchedUpper.first_output. -/
noncomputable def batchOptimality {A : Type} {r : Nat → Nat → Prop} [DecidableRel r]
    (bLt : A → A → Prop) [IsWellOrder A bLt]
    (D : BatchedUpper.BlockCopy A bLt r) (nz : ∃ x, bLt x D.top)
    (row : A → Nat → Nat)
    (inc : ∀ b, bLt b D.top → ∀ i j, i < j → r (row b i) (row b j))
    (cross : ∀ a b, bLt a b → bLt b D.top → ∀ i j, r (row a i) (row b j)) :
    Capability.Strategy.StrategyOptimality (ReadingAdversary.batchProblem r)
      (· ≤ ·) Order.succ (strategyRank r) (strategyRanks r) := by
  let S : (ReadingAdversary.batchProblem r).Strategy := BatchedUpper.strategy D
  have H := BatchedUpper.correct D IsWellOrder.wf (fun a b c => IsTrans.trans a b c)
  refine ⟨S,H,?_⟩
  intro T ht
  have hS : strategyRank r S [] = 1+Ordinal.typein bLt D.top :=
    (strategyRank_actual r S H []).trans (batchExact bLt D nz row inc cross)
  rw [hS,strategyRank_actual r T ht]
  exact batchBlockLower bLt D.top nz row inc cross T ht

/-- Ordinal division supplies true block coordinates from every given
decomposition of an infinite well-order. The block carrier is small:
the initial segment of ordinal `succ beta`, shrunk by Mathlib. -/
noncomputable def blockIndex (beta q : Ordinal.{0}) (h : q≤beta) :
    (Order.succ beta).ToType :=
  Ordinal.enum (α := (Order.succ beta).ToType) (· < ·) ⟨q,by simpa [Ordinal.type_toType,Order.lt_succ_iff] using h⟩

theorem blockIndex_value (beta q : Ordinal.{0}) (h : q≤beta) :
    Ordinal.typein (α := (Order.succ beta).ToType) (· < ·) (blockIndex beta q h) = q := by
  unfold blockIndex
  exact Ordinal.typein_enum _ _

noncomputable def remainder (o : Ordinal.{0}) : Nat :=
  Classical.choose (Ordinal.lt_omega0.mp (Ordinal.mod_lt o (by exact Ordinal.omega0_ne_zero)))

theorem remainder_value (o : Ordinal.{0}) :
    o % Ordinal.omega0 = (remainder o : Ordinal.{0}) :=
  Classical.choose_spec (Ordinal.lt_omega0.mp (Ordinal.mod_lt o (by exact Ordinal.omega0_ne_zero)))

theorem quotient_value (o : Ordinal.{0}) :
    Ordinal.omega0 * (o / Ordinal.omega0) + (remainder o : Ordinal.{0}) = o := by
  rw [← remainder_value,Ordinal.div_add_mod]

theorem quotient_le (r : Nat → Nat → Prop) [IsWellOrder Nat r]
    (beta : Ordinal.{0}) (n : Nat)
    (decomp : Ordinal.type r = Ordinal.omega0 * beta + n) (x : Nat) :
    Ordinal.typein r x / Ordinal.omega0 ≤ beta := by
  apply (Ordinal.div_le Ordinal.omega0_ne_zero).mpr
  rw [Ordinal.mul_succ]
  apply lt_trans (Ordinal.typein_lt_type r x)
  rw [decomp]
  exact add_lt_add_right (Ordinal.natCast_lt_omega0 n) _

noncomputable def nativeBlock (r : Nat → Nat → Prop) [IsWellOrder Nat r]
    (beta : Ordinal.{0}) (x : Nat) : Option (Order.succ beta).ToType := by
  classical
  exact if h : Ordinal.typein r x / Ordinal.omega0 < beta then
    some (blockIndex beta _ h.le) else none

theorem nativeBlock_some (r : Nat → Nat → Prop) [IsWellOrder Nat r]
    (beta : Ordinal.{0}) (x : Nat) (a : (Order.succ beta).ToType)
    (h : nativeBlock r beta x = some a) :
    Ordinal.typein r x / Ordinal.omega0 < beta ∧
    Ordinal.typein (α := (Order.succ beta).ToType) (· < ·) a = Ordinal.typein r x / Ordinal.omega0 := by
  classical
  unfold nativeBlock at h
  split at h
  · rename_i hx
    have e := Option.some.inj h
    exact ⟨hx,by rw [← e,blockIndex_value]⟩
  · cases h

theorem nativeBlock_none (r : Nat → Nat → Prop) [IsWellOrder Nat r]
    (beta : Ordinal.{0}) (x : Nat) (h : nativeBlock r beta x=none) :
    beta ≤ Ordinal.typein r x / Ordinal.omega0 := by
  classical
  unfold nativeBlock at h
  split at h
  · cases h
  · exact le_of_not_gt ‹¬ Ordinal.typein r x / Ordinal.omega0 < beta›

noncomputable def blockCopy (r : Nat → Nat → Prop) [IsWellOrder Nat r]
    (beta : Ordinal.{0}) (n : Nat)
    (decomp : Ordinal.type r=Ordinal.omega0*beta+n) :
    BatchedUpper.BlockCopy (Order.succ beta).ToType (· < ·) r := by
  classical
  refine ⟨blockIndex beta beta le_rfl,n,nativeBlock r beta,
    fun x => remainder (Ordinal.typein r x),?_,?_,?_,?_⟩
  · intro x b hb
    have h := nativeBlock_some r beta x b hb
    apply (Ordinal.typein_lt_typein (α := (Order.succ beta).ToType) (· < ·)).mp
    simpa only [blockIndex_value,h.2] using h.1
  · intro x hx
    have eq := le_antisymm (quotient_le r beta n decomp x) (nativeBlock_none r beta x hx)
    have h := Ordinal.typein_lt_type r x
    rw [← quotient_value (Ordinal.typein r x),eq,decomp] at h
    exact_mod_cast ((add_lt_add_iff_left _).mp h)
  · intro x y b hyx hb
    have px := nativeBlock_some r beta x b hb
    have h := (Ordinal.typein_lt_typein r).mpr hyx
    have qle := Ordinal.div_le_left h.le Ordinal.omega0
    have qb := lt_of_le_of_lt qle px.1
    let a := blockIndex beta _ qb.le
    have ha : nativeBlock r beta y=some a := by simp [nativeBlock,qb,a]
    refine ⟨a,ha,?_⟩
    rcases qle.eq_or_lt with e | e
    · right
      have haEq : a=b := (Ordinal.typein_injective (α := (Order.succ beta).ToType) (· < ·))
        (by rw [px.2,show Ordinal.typein (α := (Order.succ beta).ToType) (· < ·) a = _ from blockIndex_value _ _ _]; exact e)
      refine ⟨haEq,?_⟩
      have h' := h
      rw [← quotient_value (Ordinal.typein r x),← quotient_value (Ordinal.typein r y),e] at h'
      exact_mod_cast ((add_lt_add_iff_left _).mp h')
    · left
      apply (Ordinal.typein_lt_typein (α := (Order.succ beta).ToType) (· < ·)).mp
      rw [px.2,show Ordinal.typein (α := (Order.succ beta).ToType) (· < ·) a = _ from blockIndex_value _ _ _]
      exact e
  · intro x y hyx hx hy
    have eqx := le_antisymm (quotient_le r beta n decomp x) (nativeBlock_none r beta x hx)
    have eqy := le_antisymm (quotient_le r beta n decomp y) (nativeBlock_none r beta y hy)
    have h := (Ordinal.typein_lt_typein r).mpr hyx
    rw [← quotient_value (Ordinal.typein r x),← quotient_value (Ordinal.typein r y),eqx,eqy] at h
    exact_mod_cast ((add_lt_add_iff_left _).mp h)

theorem ordinalRow_lt (beta q : Ordinal.{0}) (h : q<beta) (i : Nat) :
    Ordinal.omega0*q+(i : Ordinal.{0}) < Ordinal.omega0*beta := by
  apply lt_of_lt_of_le _ (mul_le_mul_right (Order.succ_le_iff.mpr h) _)
  rw [Ordinal.mul_succ]
  exact add_lt_add_right (Ordinal.natCast_lt_omega0 i) _

noncomputable def actualRow (r : Nat → Nat → Prop) [IsWellOrder Nat r]
    (beta : Ordinal.{0}) (n : Nat)
    (decomp : Ordinal.type r=Ordinal.omega0*beta+n)
    (a : (Order.succ beta).ToType) (i : Nat) : Nat := by
  classical
  let q := Ordinal.typein (α := (Order.succ beta).ToType) (· < ·) a
  exact if h : q<beta then
    Ordinal.enum r ⟨Ordinal.omega0*q+i,by
      rw [decomp]
      exact (ordinalRow_lt beta q h i).trans_le (le_self_add)⟩
  else 0

theorem actualRow_value (r : Nat → Nat → Prop) [IsWellOrder Nat r]
    (beta : Ordinal.{0}) (n : Nat)
    (decomp : Ordinal.type r=Ordinal.omega0*beta+n)
    (a : (Order.succ beta).ToType) (i : Nat)
    (h : Ordinal.typein (α := (Order.succ beta).ToType) (· < ·) a<beta) :
    Ordinal.typein r (actualRow r beta n decomp a i) =
      Ordinal.omega0*Ordinal.typein (α := (Order.succ beta).ToType) (· < ·) a+i := by
  classical
  simp [actualRow,h,Ordinal.typein_enum]

/-- A well-order of infinite type has a positive omega-quotient. -/
theorem quotient_pos (lambda : Ordinal.{0}) (hinf : Ordinal.omega0≤lambda) :
    0<lambda / Ordinal.omega0 := by
  by_contra! notpos
  have eq : lambda / Ordinal.omega0 = 0 := le_antisymm notpos zero_le
  have decomp := quotient_value lambda
  rw [eq,mul_zero,zero_add] at decomp
  rw [← decomp] at hinf
  exact (not_le_of_gt (Ordinal.natCast_lt_omega0 _)) hinf

theorem rowInc (r : Nat → Nat → Prop) [IsWellOrder Nat r]
    (beta : Ordinal.{0}) (n : Nat)
    (decomp : Ordinal.type r=Ordinal.omega0*beta+n)
    (b : (Order.succ beta).ToType) (hb : b<(blockCopy r beta n decomp).top)
    (i j : Nat) (hij : i<j) :
    r (actualRow r beta n decomp b i) (actualRow r beta n decomp b j) := by
  have bb := (Ordinal.typein_lt_typein (α := (Order.succ beta).ToType) (· < ·)).mpr hb
  have top : Ordinal.typein (α := (Order.succ beta).ToType) (· < ·)
      (blockCopy r beta n decomp).top=beta := blockIndex_value beta beta le_rfl
  rw [top] at bb
  apply (Ordinal.typein_lt_typein r).mp
  rw [actualRow_value r beta n decomp b i bb,actualRow_value r beta n decomp b j bb]
  exact add_lt_add_right (by exact_mod_cast hij) _

theorem rowCross (r : Nat → Nat → Prop) [IsWellOrder Nat r]
    (beta : Ordinal.{0}) (n : Nat)
    (decomp : Ordinal.type r=Ordinal.omega0*beta+n)
    (a b : (Order.succ beta).ToType) (ab : a<b)
    (btop : b<(blockCopy r beta n decomp).top) (i j : Nat) :
    r (actualRow r beta n decomp a i) (actualRow r beta n decomp b j) := by
  have ob := (Ordinal.typein_lt_typein (α := (Order.succ beta).ToType) (· < ·)).mpr btop
  have oa := (Ordinal.typein_lt_typein (α := (Order.succ beta).ToType) (· < ·)).mpr ab
  have top : Ordinal.typein (α := (Order.succ beta).ToType) (· < ·)
      (blockCopy r beta n decomp).top=beta := blockIndex_value beta beta le_rfl
  rw [top] at ob
  apply (Ordinal.typein_lt_typein r).mp
  rw [actualRow_value r beta n decomp a i (oa.trans ob),
      actualRow_value r beta n decomp b j ob]
  exact (ordinalRow_lt _ _ oa i).trans_le le_self_add

theorem positiveBlock (r : Nat → Nat → Prop) [IsWellOrder Nat r]
    (beta : Ordinal.{0}) (hp : 0<beta) (n : Nat)
    (decomp : Ordinal.type r=Ordinal.omega0*beta+n) :
    ∃ a, a<(blockCopy r beta n decomp).top := by
  refine ⟨blockIndex beta 0 hp.le,?_⟩
  apply (Ordinal.typein_lt_typein (α := (Order.succ beta).ToType) (· < ·)).mp
  change Ordinal.typein (α := (Order.succ beta).ToType) (· < ·) (blockIndex beta 0 hp.le) <
    Ordinal.typein (α := (Order.succ beta).ToType) (· < ·) (blockIndex beta beta le_rfl)
  rw [blockIndex_value,blockIndex_value]
  exact hp

/-- Exact batch optimum for the canonical block decomposition. -/
noncomputable def generalBatchOptimality (r : Nat → Nat → Prop)
    [DecidableRel r] [IsWellOrder Nat r]
    (beta : Ordinal.{0}) (hp : 0 < beta) (n : Nat)
    (decomp : Ordinal.type r=Ordinal.omega0*beta+n) :
    Capability.Strategy.StrategyOptimality (ReadingAdversary.batchProblem r)
      (· ≤ ·) Order.succ (strategyRank r) (strategyRanks r) :=
  batchOptimality (· < ·) (blockCopy r beta n decomp) (positiveBlock r beta hp n decomp)
    (actualRow r beta n decomp) (rowInc r beta n decomp) (rowCross r beta n decomp)

/-- Actual host-optimal batch strategy on every infinite numerical
well-order, with no independently assumed coordinates or row data. -/
noncomputable def allInfiniteBatchOptimality (r : Nat → Nat → Prop)
    [DecidableRel r] [IsWellOrder Nat r] (hinf : Ordinal.omega0≤Ordinal.type r) :
    Capability.Strategy.StrategyOptimality (ReadingAdversary.batchProblem r)
      (· ≤ ·) Order.succ (strategyRank r) (strategyRanks r) :=
  generalBatchOptimality r (Ordinal.type r/Ordinal.omega0) (quotient_pos _ hinf)
    (remainder (Ordinal.type r)) (quotient_value _).symm

/-- Exact numerical ordinal statement of Article5's Batches theorem. -/
theorem allInfiniteBatchRank (r : Nat → Nat → Prop) [DecidableRel r]
    [IsWellOrder Nat r] (hinf : Ordinal.omega0≤Ordinal.type r) :
    strategyRank r (allInfiniteBatchOptimality r hinf).strategy [] =
      1 + Ordinal.type r / Ordinal.omega0 := by
  let beta := Ordinal.type r/Ordinal.omega0
  let n := remainder (Ordinal.type r)
  let decomp : Ordinal.type r=Ordinal.omega0*beta+n := (quotient_value _).symm
  let D := blockCopy r beta n decomp
  unfold allInfiniteBatchOptimality generalBatchOptimality batchOptimality
  change strategyRank r (BatchedUpper.strategy D) [] = 1+beta
  have H := BatchedUpper.correct D IsWellOrder.wf (fun a b c => IsTrans.trans a b c)
  rw [strategyRank_actual _ _ H]
  have ex := batchExact (· < ·) D (positiveBlock r beta (quotient_pos _ hinf) n decomp)
    (actualRow r beta n decomp) (rowInc r beta n decomp) (rowCross r beta n decomp)
  exact ex.trans (by
    change 1 + Ordinal.typein (α := (Order.succ beta).ToType) (· < ·) (blockIndex beta beta le_rfl) = 1+beta
    rw [blockIndex_value])

theorem allInfiniteBatchFirst (r : Nat → Nat → Prop) [DecidableRel r]
    [IsWellOrder Nat r] (hinf : Ordinal.omega0≤Ordinal.type r)
    (f : Nat → Nat) (t : (ReadingAdversary.batchProblem r).Transcript) (i : Nat)
    (ht : (ReadingAdversary.batchProblem r).Reachable
      (allInfiniteBatchOptimality r hinf).strategy f t)
    (ha : (allInfiniteBatchOptimality r hinf).strategy t=.answer i) :
    ¬ r (f (i+1)) (f i) ∧ ∀ j : Nat, j < i → r (f (j+1)) (f j) := by
  exact BatchedUpper.first_output _ f t i ht ha

#print axioms allInfiniteBatchFirst
#print axioms allInfiniteBatchRank
#print axioms allInfiniteBatchOptimality
#print axioms generalBatchOptimality
#print axioms blockCopy
#print axioms exactStrategyRank
#print axioms strategyRanks
#print axioms batchOptimality
#print axioms batchTerminates
#print axioms batchAnswersCorrectly
#print axioms batchExact
#print axioms allCorrectTreesWF
#print axioms blockCut
#print axioms batchBlockLower
#print axioms finitePositionExact
#print axioms batchTwoLower
#print axioms rankRecursion
#print axioms privateBounds
#print axioms privateDelay
#print axioms privateAbsorption
#print axioms chronological
end OrdinalAnalysisMathlib.ReadingRanks
