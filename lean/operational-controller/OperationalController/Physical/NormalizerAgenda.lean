import OperationalController.Physical.NormalizerStep
import ResourceAccounting.Sponsor.Queue
/-! Actual local debit and aggregate pending-work agenda. -/

/-!
**Search terms** · all commands exact live debit | arithmetic zipper |
all ordinary branches issued | no badness | at most four withdrawals |
full administrative decrease

No interpretation or typing assumption on the current store appears
in the debit. Funding is needed only at launch.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta Path)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)

def span (hk : 1 < k) : Work R k C → Nat
  | .exec .. => 1
  | .play p q z => count (rate (signedView p).head (signedView q).head) (step hk (.play p q z))
  | .arith (.hyp ..) _ _ | .retLine _ (.use _) | .retLine _ (.refute _) => 1
  | _ => 0

theorem span_bound (hk : 1 < k) (x : Work R k C) : span hk x ≤ 4 := by
  cases x with
  | exec => simp [span]
  | play p q _ => exact upper (signedView p).head (signedView q).head _
  | arith d _ _ => cases d <;> simp [span]
  | retLine _ j => cases j <;> simp [span]

theorem arithmetic (hk : 1 < k) {x y : E} (d : ILine k F x y)
    (g : Env (Code R k) k C F) (j : Kont (Code R k) k C x y) :
    Pays hk (span hk (.arith d g j)) (price hk (.arith d g j))
      (debt (.arith d g j)) (arithStep d g j) := by
  cases d
  case hyp read =>
    change Pays hk 1 (.apply (passV (get (env hk g) read.slot) (kont hk j)) .unit) _ _
    rw [read_cell]
    exact paid (.one rfl)
  all_goals constructor
  all_goals first
    | exact .nil _
    | (rw [price,ILine.hypotheses,pending_append]; exact .nil _)
    | (intro _; simp only [arithStep,owed,debt,StockLazyUnifiedAdminDebt.command,
        StockLazyUnifiedAdminDebt.line,StockLazyUnifiedAdminDebt.kont]; omega)

theorem returnLine (hk : 1 < k) {x y : E} (d : ILine k C x y)
    (j : Kont (Code R k) k C x y) :
    Pays hk (span hk (.retLine d j)) (price hk (.retLine d j))
      (debt (.retLine d j)) (retLineStep d j) := by
  cases j
  case use => exact paid (.one rfl)
  case refute => exact paid (.one rfl)
  all_goals
    refine ⟨.nil _,fun _ => ?_⟩
    simp only [retLineStep,owed,debt,StockLazyUnifiedAdminDebt.command,
      StockLazyUnifiedAdminDebt.kont]
    omega

theorem exact_debit (hk : 1 < k) (x : Work R k C) :
    Pays hk (span hk x) (price hk x) (debt x) (step hk x) := by
  cases x with
  | exec c g => rw [enter_exact hk c g]; exact paid (.one rfl)
  | play p q z => exact play_spends hk p q z
  | arith d g j => exact arithmetic hk d g j
  | retLine d j => exact returnLine hk d j

theorem residual (hk : 1 < k) (x : Work R k C) (f : Funded (price hk x)) :
    Funded (after hk (step hk x)) := (exact_debit hk x).1.spends.funded f

#print axioms span_bound
#print axioms exact_debit
#print axioms residual

end StockSponsor.Live


/-!
**Search terms** · agenda scheduling | untouched right premise |
paired withdrawal | all ordinary cuts | actual command occurrence |
same pending tail | cast debt | finite administrative block
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta Path)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)

open StockLazyUnifiedSafe (Strong Keeps children)

abbrev Job (R : Root) (k : Nat) := Σ C, Work R k C
abbrev Agenda (R : Root) (k : Nat) := List (Job R k)

def bills (hk : 1 < k) (w : Agenda R k) : Queue := w.map (fun z => price hk z.2)
def debts (w : Agenda R k) := (w.map (fun z => debt z.2)).sum
def dial (hk : 1 < k) (w : Agenda R k) : Dial := ⟨bills hk w,debts w⟩

/-- A return consumes the finished zero. A split spends the common
reserve and installs *both* live permissions. No other operation
of the administrator changes the queue. -/
def dispatch : Edit R k C → Nat
  | .done .. | .identity .. | .andF .. => 1
  | _ => 0

theorem dispatch_exact (hk : 1 < k) (u : Edit R k C) (w : Agenda R k) :
    Moves (dispatch u) (after hk u :: bills hk w) (bills hk (children u ++ w)) := by
  cases u <;> first | exact .nil _ | exact .one rfl

theorem debts_after (u : Edit R k C) (w : Agenda R k) :
    debts (children u ++ w) = owed u + debts w := by
  cases u <;> simp only [debts,children,owed,List.map_append,List.sum_append,
    List.map_nil,List.map_cons,List.sum_cons,List.sum_nil,Nat.add_zero]

def costSteps (hk : 1 < k) (x : Work R k C) := span hk x + dispatch (step hk x)

theorem costBound (hk : 1 < k) (x : Work R k C) : costSteps hk x ≤ 5 := by
  have d : dispatch (step hk x) ≤ 1 := by cases step hk x <;> simp [dispatch]
  exact Nat.add_le_add (span_bound hk x) d

theorem scheduled (hk : 1 < k) (x : Work R k C) (w : Agenda R k) :
    Moves (costSteps hk x) (bills hk (⟨C,x⟩::w)) (bills hk (children (step hk x) ++ w)) ∧
    (costSteps hk x = 0 → debts (children (step hk x) ++ w) < debts (⟨C,x⟩::w)) := by
  have paid := exact_debit hk x
  refine ⟨(paid.1.keep _).trans (dispatch_exact hk _ w),fun h => ?_⟩
  rw [debts_after]
  exact Nat.add_lt_add_right (paid.2 (Nat.eq_zero_of_add_eq_zero_right h)) _

theorem advance (hk : 1 < k) (x : Work R k C) (w : Agenda R k) :
    Falls (dial hk (children (step hk x) ++ w)) (dial hk (⟨C,x⟩::w)) :=
  ⟨_,scheduled hk x w⟩

theorem preserves (hk : 1 < k) (x : Work R k C) (h : Strong x) : Keeps (step hk x) := by
  have ok := StockLazyUnifiedSafe.enginePreserve hk x h
  have lemma' (u : Result R k C) (v : u.Proper) (s : StockLazyUnifiedSafe.ResultKeeps u) :
      Keeps (publish hk u v) := by
    cases u <;> first | exact s | contradiction
  exact lemma' _ _ ok

/-- This inclusion is the original ordered child list, including
the goals reached from the actual internal publications. -/
theorem strongChild (hk : 1 < k) {x : Work R k C} (h : Strong x)
    {y : Job R k} (m : y ∈ children (step hk x)) : Strong y.2 :=
  StockLazyUnifiedSafe.keepsMember _ _ (preserves hk x h) m

theorem seated_backed (hk : 1 < k) (u : Handle R k F) :
    Backed (bills hk [⟨_,seed u⟩]) := by
  intro b m
  obtain rfl := List.mem_singleton.mp m
  change Funded (price hk (seed u))
  rw [seed_price]
  exact launch_valid hk u

#print axioms scheduled
#print axioms advance
#print axioms preserves
#print axioms seated_backed

end StockSponsor.Live
