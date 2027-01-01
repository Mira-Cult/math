import OrdinalAnalysisAdaptersBuchholzProof436.CutElimination
import OrdinalAnalysis.Capability.Reduction

/-!
# Operational Buchholz reduction for the textbook BI presentation

Search terms · T0Rel | numeric replacements | fundamental sequence obstruction |
hydraStep | age-preserving reduction | bar induction

All operational comparisons here are single steps. The move family is a
single battle from each standard seed with the actual stock tags. Renewal
between battles is excluded.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersBuchholzProof436.Reduction
open OrdinalAnalysis BuchholzOrdinals BuchholzOrdinals.Ordinal
open scoped BuchholzOrdinals.TextbookBuchholz

abbrev Node := reductionOrder.Carrier
def branching (a : Node) := otDom a.val = .omega
def child (a : Node) (i : Nat) : Node := ⟨stepOmegaOT i a.val, trivial⟩

theorem irrefl : Capability.Notation.OrderIrreflexive reductionOrder :=
  Capability.Notation.irrefl_ofWellFounded reductionWellFounded

theorem below : Capability.Notation.FundamentalBelow reductionOrder branching child :=
  fun _ i h => Or.inr ⟨h,i,rfl⟩

theorem covers : Capability.Notation.FundamentalCofinal reductionOrder branching child := by
  intro a b ha h
  change T0Rel b.val a.val at h
  rcases h with ⟨h|h,_⟩ | ⟨_,i,h⟩
  · exact absurd (ha.symm.trans h) (by decide)
  · exact absurd (ha.symm.trans h) (by decide)
  · exact ⟨i,Or.inl (Subtype.ext h)⟩

theorem notTransitive : ¬ Capability.Notation.OrderTransitive reductionOrder := by
  intro h
  have e : T0Rel [] twoOT :=
    h [] oneOT twoOT trivial trivial trivial (.inl ⟨.inl rfl,rfl⟩) (.inl ⟨.inl rfl,rfl⟩)
  simp [T0Rel, twoOT, otDom, pDom, stepConstOT] at e

theorem notComparable : ¬ Capability.Notation.OrderComparable reductionOrder := by
  intro h
  have e : [] = twoOT ∨ T0Rel [] twoOT ∨ T0Rel twoOT [] := h [] twoOT trivial trivial
  simp [T0Rel, twoOT, otDom, pDom, stepConstOT] at e

abbrev omegaNode : Node := ⟨dOm [],trivial⟩

/-- A replacement with a predecessor must use index zero:
positive replacements have typed domain. -/
private theorem onlyZero {a b : Node} (h : reductionOrder.lt a omegaNode)
    (p : reductionOrder.lt b a) : a.val = oneOT := by
  change T0Rel a.val (dOm []) at h
  change T0Rel b.val a.val at p
  rcases h with ⟨h,_⟩ | ⟨_,i,e⟩
  · simp [dOm,otDom,pDom] at h
  · cases i with
    | zero => exact e
    | succ i => simp [T0Rel,e,dOm,stepOmegaOT,stepOmegaP,otDom,pDom] at p

theorem notIncreasing : ¬ Capability.Notation.FundamentalIncreasing reductionOrder branching child := by
  intro h
  have e := onlyZero (below omegaNode 1 rfl) (h omegaNode 0 1 rfl (by decide))
  exact absurd e (by decide)

theorem noSequence (F : Capability.Notation.FundamentalSequence reductionOrder branching) : False := by
  have eq (n : Nat) := onlyZero (F.below omegaNode (n+1) rfl)
    (F.increasing omegaNode n (n+1) rfl (Nat.lt_succ_self n))
  have h := F.increasing omegaNode 1 2 rfl (by decide)
  rw [show F.sequence omegaNode 1 = F.sequence omegaNode 2 from
    Subtype.ext ((eq 0).trans (eq 1).symm)] at h
  exact irrefl _ trivial h

abbrev Battle := OT × Nat

def move (t s : Battle) : Prop := ∃ flag, hydraStep s.1 s.2 = some (t.1,t.2,flag)
def valid (s : Battle) := InT0 s.1 ∧ s.2 % 2 = 0

/-- No filtering by validity of the output. An actual successful step
projects to one edge, and the tag counter remains even. -/
theorem project {s t : Battle} (h : move t s) :
    T0Rel t.1 s.1 ∧ (s.2 % 2 = 0 → t.2 % 2 = 0) := by
  obtain ⟨f,h⟩ := h
  cases e : otDom s.1 <;> simp [hydraStep,e] at h
  · exact ⟨.inl ⟨.inl e,h.1.symm⟩,by rw [← h.2.1]; exact id⟩
  · exact ⟨.inl ⟨.inr e,h.1.symm⟩,by rw [← h.2.1]; exact id⟩
  · exact ⟨.inr ⟨e,s.2 / 2,h.1.symm⟩,by rw [← h.2.1]; omega⟩

/-- On every successful move the final age governed by the actual
Buchholz recursion stays fixed, even across a stock increment. -/
theorem sameFinalAge {s t : Battle} (h : move t s) :
    R s.1 (s.2 / 2 + 1) = R t.1 (t.2 / 2 + 1) := by
  obtain ⟨f,h⟩ := h
  cases e : otDom s.1 <;> simp [hydraStep,e] at h
  · rw [← h.1, ← h.2.1, R_stepConst (Or.inl e)]
  · rw [← h.1, ← h.2.1, R_stepConst (Or.inr e)]
  · rw [← h.1, ← h.2.1, R_stepOmega e, Nat.add_sub_cancel,
      show (s.2 + 2) / 2 = s.2 / 2 + 1 by omega]

def descent : Capability.Reduction.DescentSpec valid move reductionOrder where
  quote := Prod.fst
  legal _ _ := trivial
  strict _ _ _ _ h := (project h).1

theorem strict : Capability.Reduction.DescentStrict valid move reductionOrder Prod.fst :=
  descent.strict

theorem legal : Capability.Reduction.DescentLegal valid reductionOrder Prod.fst :=
  descent.legal

theorem existsLabel : Capability.Reduction.HostDescentLabelExists valid move reductionOrder :=
  ⟨descent⟩

def rounds : RuleFamily Nat Battle where
  root r := (cTower r,0)
  legal _ := valid
  step _ := move

theorem roots : Capability.Reduction.FamilyRootLegal rounds :=
  fun i => ⟨InT0_cTower i,rfl⟩

theorem closed : Capability.Reduction.FamilyMoveClosed rounds := by
  intro _ s t hs h
  refine ⟨?_, (project h).2 hs.2⟩
  rcases (project h).1 with ⟨_,e⟩ | ⟨hd,i,e⟩
  · rw [e]; exact InT0_stepConst hs.1
  · rw [e]; exact InT0_stepOmega hs.1 hd i

theorem wf : WellFounded move :=
  Subrelation.wf (fun h => (project h).1)
    (InvImage.wf Prod.fst (show WellFounded T0Rel from ⟨acc_T0Rel⟩))

theorem allStates : Capability.Reduction.FamilyAllStatesWF rounds :=
  fun _ => InvImage.wf Subtype.val wf

theorem accessible (r : Nat) : Capability.Reduction.RootedAccessibility move (rounds.root r) :=
  ⟨wf.apply _⟩

theorem starts (r : Nat) : move (stepOmegaOT 0 (cTower r),2) (rounds.root r) := by
  have hd : otDom (cTower r) = .omega := by
    have om (n : Nat) : otDom (towerOmega (n+1)) = .omega := by
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [towerOmega] at ih ⊢
        rw [otDom,pDom,ih]
    have e := om r
    simp only [towerOmega] at e
    unfold cTower seed
    rw [towerOmega,otDom,pDom,e]
  refine ⟨true,?_⟩
  change hydraStep (cTower r) 0 = _
  simp [hydraStep,hd]

end OrdinalAnalysisAdaptersBuchholzProof436.Reduction
