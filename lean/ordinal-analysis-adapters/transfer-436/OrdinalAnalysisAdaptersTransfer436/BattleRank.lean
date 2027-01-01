import Mathlib.SetTheory.Ordinal.Rank
import OrdinalAnalysisAdaptersTransfer436.BuchholzReduction
import OrdinalAnalysis.OrderTransfer
import OrdinalAnalysis.Capability.Resource

/-!
# Two ranks for textbook BI

Search terms · hydraStep | maximal history | exact battle length | T0Rel |
rank recursion | stock tags | variable launch age | supremum of deterministic ranks

All-choice rank sees every numerical replacement. A single battle makes
the one replacement prescribed by the stored tags, without renewal.
Only these deterministic ranks are calibrated at ω below.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdaptersBuchholzProof436.Reduction
open OrdinalAnalysis BuchholzOrdinals BuchholzOrdinals.Ordinal
open scoped BuchholzOrdinals.TextbookBuchholz

local instance : WellFounded T0Rel := ⟨acc_T0Rel⟩
local instance : WellFounded move := wf

/-- Upper-cut argument of OrdinalAnalysisMathlib.ReadingRanks.rankRecursion,
specialized to small states to avoid importing the reading games. -/
private theorem rankCut {A : Type} (r : A → A → Prop) [WellFounded r] :
    Capability.Calibration.RankRecursion r (· ≤ ·) Order.succ (WellFounded.rank r) where
  exact s u := by
    rw [WellFounded.rank_eq r s, Ordinal.iSup_le_iff]
    exact ⟨fun h t e => h ⟨t,e⟩, fun h t => h t.val t.property⟩

def treeRank := WellFounded.rank T0Rel
def battleRank := WellFounded.rank move

theorem treeRecursion :
    Capability.Calibration.RankRecursion T0Rel (· ≤ ·) Order.succ treeRank :=
  rankCut _

theorem battleRecursion :
    Capability.Calibration.RankRecursion move (· ≤ ·) Order.succ battleRank :=
  rankCut _

theorem upper :
    Capability.Calibration.PointwiseRankUpper (· ≤ ·) battleRank treeRank Prod.fst :=
  OrderTransfer.upperOfMap battleRecursion treeRecursion wf
    (fun _ => le_rfl) (fun _ _ _ => le_trans) (fun _ _ => Order.succ_le_succ)
    (fun _ _ h => (project h).1)

theorem uniqueMove {s t u : Battle} (ht : move t s) (hu : move u s) : t = u := by
  obtain ⟨_,h⟩ := ht
  obtain ⟨_,e⟩ := hu
  rw [h] at e
  simp at e
  exact Prod.ext e.1 e.2.1

theorem rankStep {s t : Battle} (h : move t s) :
    battleRank s = Order.succ (battleRank t) := by
  apply le_antisymm
  · apply (battleRecursion.exact s _).mpr
    intro u hu
    rw [uniqueMove hu h]
  · exact (battleRecursion.exact s _).mp le_rfl t h

/-- Already at the first legal launch the upper bound is strict. The
all-choice tree can take index one, then a capture step to the result
of index zero. The battle must start with index zero. -/
theorem firstStrict : battleRank (rounds.root 0) < treeRank (cTower 0) := by
  have skip : T0Rel (stepOmegaOT 0 (cTower 0)) (stepOmegaOT 1 (cTower 0)) :=
    .inl ⟨.inr rfl,rfl⟩
  have first : T0Rel (stepOmegaOT 1 (cTower 0)) (cTower 0) := .inr ⟨rfl,1,rfl⟩
  rw [rankStep (starts 0)]
  exact lt_of_le_of_lt (Order.succ_le_iff.mpr
    (lt_of_le_of_lt (upper _) (WellFounded.rank_lt_of_rel skip)))
    (WellFounded.rank_lt_of_rel first)

def history (s : Battle) (h : List Battle) : Prop :=
  (s :: h).IsChain (fun x y => move y x)

theorem length_le {s : Battle} {h : List Battle} (a : history s h) :
    (h.length : Ordinal) ≤ battleRank s := by
  induction h generalizing s with
  | nil => simp
  | cons t h ih =>
    obtain ⟨m,p⟩ := List.isChain_cons_cons.mp a
    rw [List.length_cons, Nat.cast_succ, rankStep m, ← Order.succ_eq_add_one]
    exact Order.succ_le_succ (ih p)

private theorem nextOrEmpty {s : Battle} (v : valid s) :
    (∃ t, move t s) ∨ s.1 = [] := by
  cases e : otDom s.1 with
  | zero => exact .inr ((otDom_eq_zero_iff _).mp e)
  | typed u => exact absurd e (InT0_not_typed v.1 u)
  | one | fan2 => exact .inl ⟨(stepConstOT s.1,s.2),false,by simp [hydraStep,e]⟩
  | omega => exact .inl ⟨(stepOmegaOT (s.2 / 2) s.1,s.2 + 2),true,by simp [hydraStep,e]⟩

/-- A maximal real history computes the rank. Each step increments age
by at most one, so this same history also bounds the final age. -/
theorem maximal (s : Battle) (v : valid s) :
    ∃ h, history s h ∧ battleRank s = h.length ∧
      R s.1 (s.2 / 2 + 1) ≤ s.2 / 2 + 1 + h.length := by
  induction s using wf.induction with
  | h s ih =>
    rcases nextOrEmpty v with ⟨t,m⟩ | e
    · obtain ⟨l,p,r,b⟩ := ih t m (closed 0 s t v m)
      refine ⟨t :: l, List.isChain_cons_cons.mpr ⟨m,p⟩,?_,?_⟩
      · rw [rankStep m,r,List.length_cons,Nat.cast_succ,Order.succ_eq_add_one]
      · rw [sameFinalAge m,List.length_cons]
        obtain ⟨_,h⟩ := m
        cases d : otDom s.1 <;> simp [hydraStep,d] at h <;> omega
    · refine ⟨[], by simp [history], ?_, by simp [e,R_zero]⟩
      apply le_antisymm
      · apply (battleRecursion.exact s _).mpr
        rintro t ⟨_,h⟩
        simp [e,hydraStep,otDom] at h
      · simp

section Launch

variable (u : Nat → Nat)

/-- The stock schedule may vary arbitrarily with tower height. Its value
is the number of tag pairs, so the initial age is `u r + 1`. -/
def launch (r : Nat) : Battle := (cTower r, 2 * u r)

theorem zeroLaunch (r : Nat) : launch (fun _ => 0) r = rounds.root r := rfl

theorem launchValid (r : Nat) : valid (launch u r) :=
  ⟨InT0_cTower r, by simp [launch]⟩

def launchRank (r : Nat) := battleRank (launch u r)
def fromLaunch (r : Nat) := history (launch u r)

private theorem finiteRank (r : Nat) : ∃ k : Nat, launchRank u r = k := by
  obtain ⟨h,_,e,_⟩ := maximal _ (launchValid u r)
  exact ⟨h.length,e⟩

/-- The unique finite ordinal index of the rank, a host quantity. -/
def duration (r : Nat) := Nat.find (finiteRank u r)

theorem launchEq (r : Nat) : launchRank u r = duration u r := Nat.find_spec (finiteRank u r)

theorem historyUpper :
    Capability.Resource.HistoryCostUpper (fromLaunch u) List.length (duration u) := by
  intro r h p
  have q : (h.length : Ordinal) ≤ launchRank u r := length_le p
  rw [launchEq] at q
  exact_mod_cast q

theorem historyAttained :
    Capability.Resource.HistoryCostAttained (fromLaunch u) List.length (duration u) := by
  intro r
  obtain ⟨h,p,e,_⟩ := maximal _ (launchValid u r)
  refine ⟨h,p,?_⟩
  have q := e.symm.trans (launchEq u r)
  exact_mod_cast q

theorem finalAgeUpper (r : Nat) :
    R (cTower r) (u r + 1) ≤ u r + 1 + duration u r := by
  obtain ⟨h,p,_,b⟩ := maximal _ (launchValid u r)
  simp only [launch, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at b
  exact le_trans b (Nat.add_le_add_left (historyUpper u r h p) _)

theorem expLower (r : Nat) : 2 ^ r ≤ duration u r :=
  Nat.le_of_add_le_add_left ((R_cTower_exp_lower r (Nat.succ_pos (u r))).trans
    (finalAgeUpper u r))

theorem bounded :
    Capability.Calibration.SupremumUpperBound (· ≤ ·) (launchRank u) Ordinal.omega0 := by
  intro r
  rw [launchEq]
  exact (Ordinal.natCast_lt_omega0 _).le

theorem least :
    Capability.Calibration.SupremumLeast (· ≤ ·) (launchRank u) Ordinal.omega0 := by
  intro a h
  apply Ordinal.omega0_le.mpr
  intro n
  apply le_trans _ (h n)
  rw [launchEq]
  exact_mod_cast le_trans (Nat.lt_two_pow_self (n := n)).le (expLower u n)

theorem calibrated :
    Capability.Calibration.SupremumCalibration (· ≤ ·) (launchRank u) Ordinal.omega0 where
  exact _ := ⟨fun h r => le_trans (bounded u r) h, least u _⟩

end Launch
end OrdinalAnalysisAdaptersBuchholzProof436.Reduction
