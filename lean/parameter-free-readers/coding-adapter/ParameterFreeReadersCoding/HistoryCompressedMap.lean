import ParameterFreeReadersCoding.HistoryCompressedBank
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat→List Nat→Bool}

def coneClosure (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (c : NTerm) : StandardProof B truth [(reachOK p t).at c,(stepT p t step c).neg] := by
  change StandardProof B truth [.all _,(stepT p t step c).neg]
  apply StandardProof.all _ _
  apply mergeDisj
  have h₁ : ((Formula.disj ((relationLiteral (reachPR p t) [.var 0,.var 1]).form false)
      (accessCone p t (.var 0))).subst (subLift (argSub c))) =
      .disj ((relationLiteral (reachPR p t) [.var 0,c.rename Nat.succ]).form false) (accessCone p t (.var 0)) := by cases c <;> rfl
  -- mergeDisj principal is inferred; normalize the actual reachOK body.
  change StandardProof B truth
    [(accessCone p t (.var 0)).subst (subLift (argSub c)),
     (((relationLiteral (reachPR p t) [.var 0,.var 1]).form false).subst (subLift (argSub c))),
      ((stepT p t step c).neg).rename Nat.succ]
  have e₁ : (accessCone p t (.var 0)).subst (subLift (argSub c))=accessCone p t (.var 0) := by cases c <;> rfl
  have e₂ : (((relationLiteral (reachPR p t) [.var 0,.var 1]).form false).subst (subLift (argSub c)))=
    (relationLiteral (reachPR p t) [.var 0,c.rename Nat.succ]).form false := rfl
  rw [e₁,e₂,Formula.neg_rename,stepTRename]
  exact parentAccessPointDirect parity p t hHist lt eq step hLt hEq hStep hB hi (.var 0) (c.rename Nat.succ)

theorem historyPhiAccess0 (p : PR 3) (t : ParameterFreeReaders.Term) (eq : Nat) :
    (accessibilityOperatorAt 0 0).mapRows (historyPhi p t eq)=accessibilityOperatorAt 0 0 := rfl

theorem historyPhiConfig (p : PR 3) (t : ParameterFreeReaders.Term) (eq step : Nat) :
    (configOperatorAt 2 step).mapRows (historyPhi p t eq)=stepT p t step (.var 0) := rfl

theorem mappedAccessFailure (φ : Nat→Formula) (hφ : ∀ i,∀ n∈(φ i).free,n=0)
    (B : Bank) (i r : Nat) (hB : B.operator i=accessibilityOperatorAt i r) (F : Formula) :
    (B.closureFailure i F).mapRows φ=strongFailure r (F.mapRows φ) := by
  rw [Bank.closureFailure,hB]
  simp only [accessibilityOperatorAt,Formula.replace,↓reduceIte,Formula.mapRows,Formula.mapRowsNeg]
  rw [←Formula.shiftParams,Formula.shiftParams_at_var,Formula.shiftParams,←Formula.mapRowsRename φ hφ]
  rfl

theorem phiOtherReplace (p : PR 3) (t : ParameterFreeReaders.Term) (eq i k : Nat) (hi : 3≤i) (hk : k≠i)
    (F : Formula) : (historyPhi p t eq k).replace (i-2) F=historyPhi p t eq k := by
  have h : 0<i-2 := by omega
  cases k with
  | zero => exact Formula.replaceLower _ _ _ (by simpa [historyPhi,Formula.lower] using h)
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => exact Formula.replaceLower _ _ _ (reachOKLower p t _ h)
      | succ k =>
        rw [historyPhiAlias p t eq _ (by omega)]
        have hneq : k+1≠i-2 := by omega
        simp [Formula.replace,hneq]

def compressedClosure (B : Bank) (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step) (hLen : 3≤B.operators.length)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hC : B.operator 2=configOperatorAt 2 step)
    (i : Nat) (u : NTerm) (hi : i<B.operators.length) :
    StandardProof (compressedBank B p t eq) truth
      [(Formula.row i u true).mapRows (historyPhi p t eq),
        ((B.operator i).at u).neg.mapRows (historyPhi p t eq)] := by
  let C := compressedBank B p t eq
  let φ := historyPhi p t eq
  have hφ := historyPhiUnary p t eq
  have h₀ : 0<C.operators.length := by rw [compressedBankLength _ _ _ _ hLen]; omega
  have hc₀ : C.operator 0=accessibilityOperatorAt 0 0 := rfl
  rw [Formula.mapRowsNeg,←Formula.mapRowsAt φ hφ]
  cases i with
  | zero =>
    change StandardProof C truth [.row 0 u true,((B.operator 0).mapRows φ |>.at u).neg]
    rw [hB,historyPhiAccess0]
    exact .closure [_] 0 u h₀ (by rw [hc₀]; exact .identity _)
  | succ i =>
    cases i with
    | zero =>
      have d : StandardProof C truth [.arith eq [u,u] true] :=
        .arithmetic eq [u,u] true (fun env=>(hEq _ _).mpr rfl)
      have he : (Formula.row 1 u true).mapRows φ=.arith eq [u,u] true := rfl
      rw [he]
      exact .weaken (by simp [Sequent.Sub]) d
    | succ i =>
      cases i with
      | zero =>
        rw [hC,historyPhiConfig]
        have he : (Formula.row 2 u true).mapRows φ=(reachOK p t).at u := rfl
        rw [he]
        have he' : (stepT p t step (.var 0)).at u=stepT p t step u := by cases u <;> rfl
        rw [he']
        exact coneClosure parity p t hHist lt eq step hLt hEq hStep hc₀ h₀ u
      | succ i =>
        let k := i+3
        have hk : 3≤k := by omega
        have hkt : k-2<C.operators.length := by rw [compressedBankLength _ _ _ _ hLen]; change i+3<B.operators.length at hi; omega
        change StandardProof C truth [((φ k).at u),(((B.operator k).mapRows φ).at u).neg]
        change StandardProof C truth [((historyPhi p t eq k).at u),(((B.operator k).mapRows (historyPhi p t eq)).at u).neg]
        rw [historyPhiAlias p t eq k hk,compressedAliasOperator B p t eq k hk]
        change StandardProof C truth [.row (k-2) u true,((C.operator (k-2)).at u).neg]
        exact .closure [_] _ _ hkt (.identity _)

def compressedLeast (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term)
    (lt eq : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hLen : 3≤B.operators.length) (hB : B.operator 0=accessibilityOperatorAt 0 0)
    (hN : B.operator 1=accessibilityOperatorAt 1 lt)
    (i : Nat) (F : Formula) (u : NTerm) (hi : i<B.operators.length) :
    Option (StandardProof (compressedBank B p t eq) truth
      ([.row i u false,B.closureFailure i F,F.at u].map (Formula.mapRows (historyPhi p t eq)))) := by
  let C := compressedBank B p t eq
  let φ := historyPhi p t eq
  let G := F.mapRows φ
  have hφ := historyPhiUnary p t eq
  have h₀ : 0<C.operators.length := by rw [compressedBankLength _ _ _ _ hLen]; omega
  have hc₀ : C.operator 0=accessibilityOperatorAt 0 0 := rfl
  cases i with
  | zero =>
    apply some
    simp only [List.map_cons,List.map_nil]
    rw [←Formula.mapRowsAt (historyPhi p t eq) hφ]
    change StandardProof C truth [.row 0 u false,(B.closureFailure 0 F).mapRows φ,G.at u]
    rw [mappedAccessFailure φ hφ B 0 0 hB]
    have he : C.closureFailure 0 G=strongFailure 0 G := by
      rw [Bank.closureFailure,hc₀]
      simp only [accessibilityOperatorAt,Formula.replace,↓reduceIte]
      rw [←Formula.shiftParams,Formula.shiftParams_at_var]
      rfl
    rw [←he]
    exact .least 0 G u h₀
  | succ i =>
    cases i with
    | zero =>
      apply some
      simp only [List.map_cons,List.map_nil]
      rw [←Formula.mapRowsAt (historyPhi p t eq) hφ]
      rw [mappedAccessFailure (historyPhi p t eq) hφ B 1 lt hN]
      exact .weaken (by simp [Sequent.Sub,G,φ]) (leastNumericDirect (B:=C) (truth:=truth) lt hLt G u)
    | succ i =>
      cases i with
      | zero => exact none
      | succ i =>
        apply some
        simp only [List.map_cons,List.map_nil]
        rw [←Formula.mapRowsAt (historyPhi p t eq) hφ]
        let k := i+3
        have hk : 3≤k := by omega
        have hkt : k-2<C.operators.length := by rw [compressedBankLength _ _ _ _ hLen]; change i+3<B.operators.length at hi; omega
        change StandardProof C truth [((φ k).at u).neg,(B.closureFailure k F).mapRows φ,G.at u]
        change StandardProof C truth [((historyPhi p t eq k).at u).neg,(B.closureFailure k F).mapRows (historyPhi p t eq),G.at u]
        rw [Formula.mapRowsClosureFailure (historyPhi p t eq) hφ B C k (k-2) (historyPhiAlias p t eq k hk)
          (fun j hj=>phiOtherReplace p t eq k j hk hj) (compressedAliasOperator B p t eq k hk)]
        rw [historyPhiAlias p t eq k hk]
        change StandardProof C truth [.row (k-2) u false,C.closureFailure (k-2) G,G.at u]
        exact .least _ G u hkt

/-- All closure instances and every actual alias/numeric/history
leastness instance have explicit source backends in the smaller
bank. Only leastness of the virtual configuration row is not
admitted; candidate proofs using its closure are fully translatable. -/
def compressedMap (B : Bank) (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step) (hLen : 3≤B.operators.length)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hN : B.operator 1=accessibilityOperatorAt 1 lt)
    (hC : B.operator 2=configOperatorAt 2 step) : SourceRowMap B (compressedBank B p t eq) truth where
  φ := historyPhi p t eq
  unary := historyPhiUnary p t eq
  eqSymbol := eq
  eqParity := hEq
  closure := compressedClosure B parity p t hHist lt eq step hLt hEq hStep hLen hB hC
  least := compressedLeast B p t lt eq hLt hLen hB hN

theorem compressedLeastSome (B : Bank) (p : PR 3) (t : ParameterFreeReaders.Term)
    (lt eq : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hLen : 3≤B.operators.length) (hB : B.operator 0=accessibilityOperatorAt 0 0)
    (hN : B.operator 1=accessibilityOperatorAt 1 lt)
    (i : Nat) (F : Formula) (u : NTerm) (hi : i<B.operators.length) (hne : i≠2) :
    (compressedLeast B p t lt eq hLt hLen hB hN i F u hi).isSome=true := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => exact False.elim (hne rfl)
      | succ i => rfl

/-- Exact s+1 compressed history source endpoint. The original bank
has the history, numeric and configuration rows followed by s alias
rows. Actual source proof interpretation removes the two arithmetic
rows and retains the history and all s aliases. The syntactic safety
condition says the source proof uses configuration closure but not
leastness of the configuration row. -/
def compressedHistoryTop (B : Bank) (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step) (hLen : 3≤B.operators.length)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hN : B.operator 1=accessibilityOperatorAt 1 lt)
    (hC : B.operator 2=configOperatorAt 2 step)
    (dCfg : StandardProof B truth [.row 2 (.num (configCode (.eval t [] .done))) true])
    (hSafe : dCfg.leastAllowed (fun i=>i != 2)=true) :
    StandardProof (compressedBank B p t eq) truth [.row 0 (.num 0) true] := by
  let M := compressedMap B parity p t hHist lt eq step hLt hEq hStep hLen hB hN hC
  have hs : (dCfg.mapRows M).isSome=true :=
    StandardProof.mapRowsSome M (fun i=>i != 2) (fun i F u hi ha=>
      compressedLeastSome B p t lt eq hLt hLen hB hN i F u hi (by simpa using ha)) dCfg hSafe
  have d := (dCfg.mapRows M).get hs
  change StandardProof (compressedBank B p t eq) truth [(reachOK p t).at (.num (configCode (.eval t [] .done)))] at d
  exact historyTopFromReach parity p t hHist lt eq hLt hEq (compressedHistoryOperator _ _ _ _)
    (by rw [compressedBankLength _ _ _ _ hLen]; omega) d

#print axioms compressedHistoryTop
#print axioms compressedMap
end ParameterFreeReaders.Buchholz.ID.ND
