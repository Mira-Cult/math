import SourceProofTransport.Indexed.StockIndexedUnifiedPrefixBridge

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedCausalSupport
open StockTheoryLeafEnvelope (Root)
open StockIndexedUnifiedBoundaries (MatReply guardKey)
open StockIndexedUnifiedPrefix
open StockIndexedUnifiedPrefixBridge (runPastReached)
open TypedPartialObservation

/-- Exactly the finite consumed support, not all values of the provider,
determines the entire original reached typed state. In particular both
the selected source and the unchanged saved continuation survive. -/
theorem sameReached {R : Root} {k : Nat} (hk : 1 < k)
    (old new : Valuation (MatReply (R:=R) (k:=k))) {n : Nat} {s t : State R k}
    (h : Reached hk old n s t)
    (same : agrees new (run old (drive hk n s)).support) :
    Reached hk new n s t := by
  induction h with
  | here s => exact .here s
  | step e _ ih =>
    cases e with
    | action a got chosen =>
      exact .step (.action a got chosen) (ih (by simpa only [drive,got,chosen] using same))
    | leaf p b got present =>
      simp only [drive,got,run,present,push] at same
      have chosen := same ⟨.leaf (StockIndexedUnifiedFrontend23.Pending.key p),b⟩ (List.mem_cons_self ..)
      have tail : agrees new _ := fun q belongs => same q (List.mem_cons_of_mem _ belongs)
      exact .step (.leaf p b got chosen) (ih tail)
    | guard g m env b got present =>
      simp only [drive,got,run,present,push] at same
      have chosen := same ⟨guardKey g,b⟩ (List.mem_cons_self ..)
      have tail : agrees new _ := fun q belongs => same q (List.mem_cons_of_mem _ belongs)
      exact .step (.guard g m env b got chosen) (ih tail)

theorem exactBudgetExposesOnlyCutoff {R : Root} {k : Nat} (hk : 1 < k)
    (old new : Valuation (MatReply (R:=R) (k:=k))) {n : Nat} {s t : State R k}
    (h : Reached hk old n s t)
    (same : agrees new (run old (drive hk n s)).support) :
    Reached hk new n s t ∧ run new (drive hk n s) =
      ⟨(run old (drive hk n s)).support,.complete (.cutoff t)⟩ := by
  have exact := sameReached hk old new h same
  obtain ⟨_,_,prior⟩ := runPastReached hk old h
  have oldEnd : (run old (drive hk n s)).out = .complete (.cutoff t) := by
    simpa only [Nat.add_zero,drive,run] using congrArg Report.out (prior 0)
  have r := completedStable old new (drive hk n s) same oldEnd
  refine ⟨exact,r.trans ?_⟩
  cases e : run old (drive hk n s) with
  | mk supp out =>
    have e' : out = .complete (.cutoff t) := by simpa only [e] using oldEnd
    rw [e']

#print axioms sameReached
#print axioms exactBudgetExposesOnlyCutoff
end StockIndexedUnifiedCausalSupport
