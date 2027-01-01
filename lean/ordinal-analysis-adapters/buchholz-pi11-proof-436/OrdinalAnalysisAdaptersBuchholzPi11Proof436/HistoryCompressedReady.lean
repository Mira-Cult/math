import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryNumericReady
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Lean Meta Elab Tactic
elab "reduce_ready_nat" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    unless goal.getAppFn.constName? == some ``ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady do throwError "not readiness"
    let as := goal.getAppArgs
    let d ← withTransparency .default (whnf as.back!)
    if d == as.back! then throwError "unchanged"
    let g' ← g.change (← mkAppM ``ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady #[as[0]!,as[1]!,d])
    replaceMainGoal [g']
elab "reduce_rec_cast" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    unless goal.getAppFn.constName? == some ``ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady do throwError "not readiness"
    let as := goal.getAppArgs
    let d := as.back!.consumeMData
    unless d.getAppFn.constName? == some ``Eq.rec do throwError "not equality recursor"
    let ds := d.getAppArgs
    let d' ← mkAppM ``Eq.mp #[ds[5]!,ds[3]!]
    let g' ← g.change (← mkAppM ``ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady #[as[0]!,as[1]!,d'])
    replaceMainGoal [g']
elab "reduce_reflexive_rec" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let goal := (← instantiateMVars (← g.getType)).consumeMData
    unless goal.getAppFn.constName? == some ``ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady do throwError "not readiness"
    let as := goal.getAppArgs
    let d := as.back!.consumeMData
    let some fn := d.getAppFn.constName? | throwError "not recursor"
    unless fn == ``Eq.rec || fn == ``Eq.ndrec || fn == ``Eq.recOn || fn == ``Eq.ndrecOn do throwError "not equality transport"
    let ds := d.getAppArgs
    -- Equality proof arguments with definitionally equal endpoints can be replaced by rfl.
    let mut ds' := ds
    for idx in [:ds.size] do
      let ty ← whnf (← inferType ds[idx]!)
      if ty.getAppFn.constName? == some ``Eq then
        let es := ty.getAppArgs
        if ← isDefEq es[1]! es[2]! then
          ds' := ds'.set! idx (← mkEqRefl es[1]!)
    let d' ← withTransparency .default (whnf (mkAppN d.getAppFn ds'))
    if d' == d then throwError "unchanged"
    let g' ← g.change (← mkAppM ``ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady #[as[0]!,as[1]!,d'])
    replaceMainGoal [g']
namespace ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
open Aperture.Bridge ParameterFreeReaders.Buchholz.ID ParameterFreeReaders.Numeric
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}
theorem constantLeast (R F : Formula) (u : NTerm) : PRAReady history op (ND.constantLeast (B:=B) (truth:=truth) R F u) := by
  unfold ND.constantLeast
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | reduce_rec_cast | reduce_reflexive_rec | reduce_ready_nat | dsimp only [Nat.casesAuxOn, Nat.rec] | rfl | simp only [Formula.at,Formula.subst,Formula.neg_subst,Formula.neg_neg]
theorem constantVirtualLeast (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term) (eq : Nat) (hC : B.operator 2=ND.reachOK p t) (F : Formula) (u : NTerm) :
    PRAReady history op (ND.constantVirtualLeast (truth:=truth) B p t eq hC F u) := by
  unfold ND.constantVirtualLeast
  repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | reduce_rec_cast | reduce_reflexive_rec | reduce_ready_nat | dsimp only [Nat.casesAuxOn, Nat.rec] | rfl | rw [hC] | rw [Bank.closureFailure,hC,Formula.replaceLower _ _ _ (ND.reachOKLower p t 2 (by decide))] | simp only [List.map_cons,List.map_nil,Formula.mapRows,Formula.mapRowsNeg,←Formula.mapRowsAt (ND.historyPhi p t eq) (ND.historyPhiUnary p t eq),ND.reachOKFixed]

theorem constantCompressedClosure (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y) (hLen : 3≤B.operators.length)
    (hB : B.operator 0=ND.accessibilityOperatorAt 0 0) (hC : B.operator 2=ND.reachOK p t)
    (i : Nat) (u : NTerm) (hi : i<B.operators.length) :
    PRAReady history op (ND.constantCompressedClosure (truth:=truth) B p t eqSymbol hEq hLen hB hC i u hi) := by
  rcases i with _|i
  · unfold ND.constantCompressedClosure
    repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | reduce_rec_cast | reduce_reflexive_rec | reduce_ready_nat | dsimp only [Nat.casesAuxOn, Nat.rec] | rfl | rw [hB] | rw [ND.historyPhiAccess0] | simp only [Formula.mapRowsNeg,←Formula.mapRowsAt (ND.historyPhi p t eqSymbol) (ND.historyPhiUnary p t eqSymbol)]
  · rcases i with _|i
    · unfold ND.constantCompressedClosure
      repeat' first | strip_ready_cast | strip_ready_id | exact reflArithmetic (B:=ND.compressedBank B p t eqSymbol) (truth:=truth) u (fun env=>(hEq _ _).mpr rfl) | apply_history_ready_head | reduce_rec_cast | reduce_reflexive_rec | reduce_ready_nat | dsimp only [Nat.casesAuxOn, Nat.rec] | rfl | simp only [Formula.mapRowsNeg,←Formula.mapRowsAt (ND.historyPhi p t eqSymbol) (ND.historyPhiUnary p t eqSymbol)]
    · rcases i with _|i
      · unfold ND.constantCompressedClosure
        repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | reduce_rec_cast | reduce_reflexive_rec | reduce_ready_nat | dsimp only [Nat.casesAuxOn, Nat.rec] | rfl | rw [hC] | rw [ND.reachOKFixed] | simp only [Formula.mapRowsNeg,←Formula.mapRowsAt (ND.historyPhi p t eqSymbol) (ND.historyPhiUnary p t eqSymbol)]
      · unfold ND.constantCompressedClosure
        repeat' first | apply_history_ready_head | strip_ready_cast | strip_ready_id | reduce_rec_cast | reduce_reflexive_rec | reduce_ready_nat | dsimp only [Nat.casesAuxOn, Nat.rec] | rfl | rw [ND.compressedAliasOperator B p t eqSymbol (i+3) (by omega)] | rw [ND.historyPhiAlias p t eqSymbol (i+3) (by omega)] | simp only [Formula.mapRowsNeg,←Formula.mapRowsAt (ND.historyPhi p t eqSymbol) (ND.historyPhiUnary p t eqSymbol)]

theorem compressedLeast (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term) (eq : Nat)
    (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y)
    (hLen : 3≤B.operators.length) (hB : B.operator 0=ND.accessibilityOperatorAt 0 0)
    (hN : B.operator 1=ND.accessibilityOperatorAt 1 ltSymbol) (i : Nat) (F : Formula) (u : NTerm) (hi : i<B.operators.length)
    (q : StandardProof (ND.compressedBank B p t eq) truth ([.row i u false,B.closureFailure i F,F.at u].map (Formula.mapRows (ND.historyPhi p t eq))))
    (hq : ND.compressedLeast B p t ltSymbol eq hLt hLen hB hN i F u hi=some q) : PRAReady history op q := by
  rcases i with _|i
  · unfold ND.compressedLeast at hq
    cases hq
    repeat' first | strip_ready_cast | strip_ready_id | apply_history_ready_head | reduce_rec_cast | reduce_reflexive_rec | reduce_ready_nat | dsimp only [Nat.casesAuxOn, Nat.rec] | rfl | simp only [List.map_cons,List.map_nil,Formula.mapRowsNeg,←Formula.mapRowsAt (ND.historyPhi p t eq) (ND.historyPhiUnary p t eq)] | rw [ND.mappedAccessFailure _ (ND.historyPhiUnary p t eq) B 0 0 hB] | (rw [Bank.closureFailure,show (ND.compressedBank B p t eq).operator 0=ND.accessibilityOperatorAt 0 0 from rfl]; simp only [ND.accessibilityOperatorAt,Formula.replace,↓reduceIte]; rw [←Formula.shiftParams,Formula.shiftParams_at_var]; rfl)
  · rcases i with _|i
    · unfold ND.compressedLeast at hq
      cases hq
      repeat' first | strip_ready_cast | strip_ready_id | apply_history_ready_head | reduce_rec_cast | reduce_reflexive_rec | reduce_ready_nat | dsimp only [Nat.casesAuxOn, Nat.rec] | rfl | simp only [List.map_cons,List.map_nil,Formula.mapRowsNeg,←Formula.mapRowsAt (ND.historyPhi p t eq) (ND.historyPhiUnary p t eq)] | rw [ND.mappedAccessFailure _ (ND.historyPhiUnary p t eq) B 1 ltSymbol hN]
    · rcases i with _|i
      · unfold ND.compressedLeast at hq; cases hq
      · unfold ND.compressedLeast at hq
        cases hq
        repeat' first | strip_ready_cast | strip_ready_id | apply_history_ready_head | reduce_rec_cast | reduce_reflexive_rec | reduce_ready_nat | dsimp only [Nat.casesAuxOn, Nat.rec] | rfl | simp only [List.map_cons,List.map_nil,Formula.mapRowsNeg,←Formula.mapRowsAt (ND.historyPhi p t eq) (ND.historyPhiUnary p t eq)] | rw [Formula.mapRowsClosureFailure (ND.historyPhi p t eq) (ND.historyPhiUnary p t eq) B (ND.compressedBank B p t eq) (i+3) (i+3-2) (ND.historyPhiAlias p t eq _ (by omega)) (fun j hj=>ND.phiOtherReplace p t eq _ j (by omega) hj) (ND.compressedAliasOperator B p t eq _ (by omega)),ND.historyPhiAlias p t eq (i+3) (by omega)]

theorem constantCompressedLeast (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term) (eq : Nat)
    (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y)
    (hLen : 3≤B.operators.length) (hB : B.operator 0=ND.accessibilityOperatorAt 0 0)
    (hN : B.operator 1=ND.accessibilityOperatorAt 1 ltSymbol) (hC : B.operator 2=ND.reachOK p t) (i : Nat) (F : Formula) (u : NTerm) (hi : i<B.operators.length)
    (q : StandardProof (ND.compressedBank B p t eq) truth ([.row i u false,B.closureFailure i F,F.at u].map (Formula.mapRows (ND.historyPhi p t eq))))
    (hq : ND.constantCompressedLeast B p t ltSymbol eq hLt hLen hB hN hC i F u hi=some q) : PRAReady history op q := by
  unfold ND.constantCompressedLeast at hq
  split at hq
  · subst i; cases hq; apply constantVirtualLeast
  · exact compressedLeast B p t eq hLt hLen hB hN i F u hi q hq

theorem constantCompressedProof (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (hLen : 3≤B.operators.length) (hB : B.operator 0=ND.accessibilityOperatorAt 0 0)
    (hN : B.operator 1=ND.accessibilityOperatorAt 1 ltSymbol) (hC : B.operator 2=ND.reachOK p t)
    {Γ : Sequent} (d : StandardProof B truth Γ) (hd : PRAReady history op d) :
    PRAReady history op (ND.constantCompressedProof B p t ltSymbol eqSymbol hLt hEq hLen hB hN hC d) := by
  unfold ND.constantCompressedProof
  apply mapRows (ND.constantCompressedMap B p t ltSymbol eqSymbol hLt hEq hLen hB hN hC) rfl
  · exact constantCompressedClosure B p t hEq hLen hB hC
  · exact constantCompressedLeast B p t eqSymbol hLt hLen hB hN hC
  · exact hd
  · cases h : d.mapRows (ND.constantCompressedMap B p t ltSymbol eqSymbol hLt hEq hLen hB hN hC) with
    | none => simp [h] at *
    | some q=>simp [h]
#print axioms constantCompressedProof
end ParameterFreeReaders.Buchholz.ID.Candidates.PRAReady
