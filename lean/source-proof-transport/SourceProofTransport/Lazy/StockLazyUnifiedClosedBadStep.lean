import SourceProofTransport.Lazy.StockLazyUnifiedMaterialSafe
import SourceProofTransport.Lazy.StockLazyUnifiedGuardResume

set_option warningAsError true

namespace StockLazyUnifiedFront
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyUnifiedCommand StockLazyUnifiedCell StockLazyUnifiedSafe
open StockLazyUnifiedPlay (Action Action.badSuccessor)
open StockLazyUnifiedGuardPublish (GuardBody)
open StockArithmeticTerminal (badRoof badPositive badNegative noTree bad)

theorem selectedIsChild {R : Root} {k : Nat} {C : Frame}
    (a : Action (Code R k) k C) (h : badRoof (bracket C) = true) :
    ⟨(a.badSuccessor h).1,(a.badSuccessor h).2.1⟩ ∈ children a := by
  cases a with
  | go => exact List.mem_cons_self
  | andF x y l r q p t =>
    simp only [Action.badSuccessor, children]
    by_cases e : bad y = true
    · rw [dite_eq_left e]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [dite_eq_right e]
      exact List.mem_cons_self
  | andT _ _ _ _ r _ => exact False.elim (badPositive h _ r.mem)
  | fresh s f _ _ r _ _ =>
    have impossible : bad (E.all s f) = true := badNegative h r.mem
    cases impossible
  | betaT _ _ _ _ r _ => exact False.elim (badPositive h _ r.mem)
  | betaF s f t _ r _ =>
    have impossible : bad (E.ap (E.abs s f) t) = true := badNegative h r.mem
    cases impossible
  | notT _ _ r _ => exact False.elim (badPositive h _ r.mem)
  | notF f _ r _ =>
    have impossible : bad (E.neg f) = true := badNegative h r.mem
    cases impossible
  | allT _ _ _ _ r _ _ => exact False.elim (badPositive h _ r.mem)
  | done t audit => exact False.elim (noTree t h audit)
  | identity r _ => exact False.elim (badPositive h _ r.mem)

/-- Genuine selected machine actions, or one of the two *exact* owned
material resumes. The material constructors require actual issuance,
not only a well-typed lookalike publication. -/
inductive ClosedBadStep {R : Root} {k : Nat} (hk : 1 < k) :
    {C : Frame} → Cmd (Code R k) k C → badRoof (bracket C) = true →
    {D : Frame} → Cmd (Code R k) k D → badRoof (bracket D) = true → Prop where
  | action {C : Frame} {x : Cmd (Code R k) k C} {old : badRoof (bracket C) = true}
      (a : Action (Code R k) k C) (actual : next hk x = .act a) :
      ClosedBadStep hk x old (a.badSuccessor old).2.1 (a.badSuccessor old).2.2
  | theory {C : Frame} {x y : Cmd (Code R k) k C} {old : badRoof (bracket C) = true}
      (p : Pending R k C) (actual : next hk x = .pending p)
      (published : p.attempt StockAllTheoryReadyUnified.policy = some y) :
      ClosedBadStep hk x old y old
  | guard {C F D : Frame} {x : Cmd (Code R k) k C} {old : badRoof (bracket C) = true}
      {g : Guard R k F} {m : Mount k F D} {e : Env (Code R k) k C D}
      (actual : next hk x = .guard g m e) (published : GuardBody g) :
      ClosedBadStep hk x old (published.resume m e) old

theorem ClosedBadStep.preserves {R : Root} {k : Nat} {hk : 1 < k} {C D : Frame}
    {x : Cmd (Code R k) k C} {y : Cmd (Code R k) k D}
    {old : badRoof (bracket C) = true} {good : badRoof (bracket D) = true}
    (t : ClosedBadStep hk x old y good) (sx : Strong x) : Strong y := by
  cases t with
  | action a actual =>
    have safe := enginePreserve hk _ sx
    rw [actual] at safe
    exact keepsMember a _ safe (selectedIsChild a _)
  | theory p actual pub =>
    have safe := enginePreserve hk _ sx
    rw [actual] at safe
    exact p.installedStrong safe _ pub
  | guard actual pub => exact StockLazyUnifiedGuardPublish.exactResume hk _ sx actual pub

theorem closedBadAdvance {R : Root} {k : Nat} {C : Frame} (hk : 1 < k)
    (x : Cmd (Code R k) k C) (old : badRoof (bracket C) = true) :
    ∃ (D : Frame) (q : Cmd (Code R k) k D) (good : badRoof (bracket D) = true),
      ClosedBadStep hk x old q good := by
  have proper := nextTotal hk x
  cases h : next hk x with
  | act a => exact ⟨_,_,_,.action a h⟩
  | pending p =>
    obtain ⟨q,pub⟩ := p.originalPolicyTotal hk
    exact ⟨C,q,old,.theory p h pub⟩
  | guard g m e =>
    obtain ⟨b⟩ := StockLazyUnifiedGuardPublish.ready hk g
    exact ⟨C,b.resume m e,old,.guard h b⟩
  | uncompiled => rw [h] at proper; contradiction

inductive SelectedReached {R : Root} {k : Nat} (hk : 1 < k) :
    {C : Frame} → Cmd (Code R k) k C → badRoof (bracket C) = true → Prop where
  | seed {F : Frame} (h : StockLazyShellLocal.Handle R k F) (bad : badRoof (bracket F) = true) :
      SelectedReached hk (StockLazyUnifiedFront.seed h) bad
  | step {C D : Frame} {x : Cmd (Code R k) k C} {y : Cmd (Code R k) k D}
      {bad : badRoof (bracket C) = true} {good : badRoof (bracket D) = true} :
      SelectedReached hk x bad → ClosedBadStep hk x bad y good → SelectedReached hk y good

theorem selectedReachedStrong {R : Root} {k : Nat} {hk : 1 < k} {C : Frame}
    {x : Cmd (Code R k) k C} {old : badRoof (bracket C) = true}
    (h : SelectedReached hk x old) : Strong x := by
  induction h with
  | seed p _ => exact StockLazyUnifiedSafe.seed _
  | step _ t ih => exact t.preserves ih

theorem rootedClosedBadAdvance {R : Root} {k : Nat} {C : Frame} {hk : 1 < k}
    {x : Cmd (Code R k) k C} {old : badRoof (bracket C) = true}
    (h : SelectedReached hk x old) :
    Strong x ∧ ∃ (D : Frame) (q : Cmd (Code R k) k D) (good : badRoof (bracket D) = true),
      ClosedBadStep hk x old q good ∧ SelectedReached hk q good := by
  obtain ⟨D,q,good,step⟩ := closedBadAdvance hk x old
  exact ⟨selectedReachedStrong h,D,q,good,step,.step h step⟩

#print axioms selectedIsChild
#print axioms ClosedBadStep.preserves
#print axioms rootedClosedBadAdvance
end StockLazyUnifiedFront
