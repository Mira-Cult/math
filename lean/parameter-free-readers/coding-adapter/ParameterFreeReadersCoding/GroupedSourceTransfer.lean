import ParameterFreeReadersCoding.GroupedSourceMap
import ParameterFreeReadersCoding.HistoryVirtualConstant
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open PRSource (GraphParity)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relAt relationOperator relationPersistent relationFailure accessibilityOperatorAt allLeastAllowed)
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem mapRowsPersistent (φ : Nat→Formula) (hφ : ∀ i,∀ n∈(φ i).free,n=0)
    (R F : Formula) :
    (relationPersistent R F).mapRows φ=relationPersistent (R.mapRows φ) (F.mapRows φ) := by
  simp only [relationPersistent,Formula.mapRows,Formula.mapRowsNeg,Formula.shiftParams,
    ←Formula.mapRowsRename φ hφ]

theorem componentProgressForm (level i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (u : NTerm) :
    ((Formula.all (.disj R.neg (taggedMember level i (.var 0))))).at u =
      componentProgress level i R u := by
  unfold Formula.at componentProgress ND.imp
  simp only [Formula.subst,Formula.neg_subst]
  have h1 : R.subst (subLift (argSub u))=relAt R (.var 0) (u.rename Nat.succ) := by
    unfold relAt
    apply Formula.subst_congr
    intro n hn
    have hl:=hR n hn
    have he:n=0 ∨ n=1:=by omega
    rcases he with rfl|rfl <;> rfl
  have h2 : (taggedMember level i (.var 0)).subst (subLift (argSub u))=taggedMember level i (.var 0) := by
    calc
      _=(taggedMember level i (.var 0)).subst NTerm.var:=by
        apply Formula.subst_congr
        intro n hn
        have he:=taggedMemberUnary level i n hn
        subst n; rfl
      _=taggedMember level i (.var 0):=Formula.subst_var _
  rw [h1,h2]

theorem GroupPlan.aliasMappedOperator {B h} (plan : GroupPlan B h) (i : Nat)
    (hi : 0<i) (hL : i<B.operators.length) (u : NTerm) :
    ((B.operator i).at u).mapRows (groupedPhi plan.level)=
      componentProgress (plan.level i) i ((plan.edge i).mapRows (groupedPhi plan.level)) u := by
  have hb:=plan.bounds i hi hL
  have hφ: groupedPhi plan.level i=taggedMember (plan.level i) i (.var 0) := by
    cases i with
    | zero=>omega
    | succ i=>simp [groupedPhi,Nat.max_eq_right (by omega : 1≤plan.level (i+1))]
  rw [←Formula.mapRowsAt _ (groupedPhiUnary _),plan.edgeExact i hi hL]
  simp only [relationOperator,Formula.mapRows,Formula.mapRowsNeg,hφ,taggedMemberAt]
  exact componentProgressForm _ _ _ (fun n hn=>plan.edgeScope i hi hL n
    (Formula.mapRowsFree _ (groupedPhiUnary _) _ hn)) u

noncomputable def GroupPlan.closure {B h} (plan : GroupPlan B h)
    (parity : GraphParity truth) (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (i : Nat) (u : NTerm) (hi:i<B.operators.length) :
    StandardProof (plan.bank eq) truth
      [(.row i u true : Formula).mapRows (groupedPhi plan.level),((B.operator i).at u).neg.mapRows (groupedPhi plan.level)] := by
  by_cases h0:i=0
  · subst i
    have hB0 := plan.bankOperator eq 0 (by omega)
    simp only [ite_true] at hB0
    rw [Formula.mapRowsNeg,←Formula.mapRowsAt _ (groupedPhiUnary _),plan.base,groupedMapHistory]
    change StandardProof (plan.bank eq) truth [.row 0 u true,((accessibilityOperatorAt 0 0).at u).neg]
    exact .closure _ 0 u (by rw [plan.bankLength];omega) (by rw [hB0];exact .identity _)
  · have hp:0<i:=by omega
    have hb:=plan.bounds i hp hi
    have hφ: groupedPhi plan.level i=taggedMember (plan.level i) i (.var 0) := by
      cases i with
      | zero=>omega
      | succ i=>simp [groupedPhi,Nat.max_eq_right (by omega : 1≤plan.level (i+1))]
    let R:=(plan.edge i).mapRows (groupedPhi plan.level)
    have hOp : (plan.bank eq).operator (plan.level i)=groupOperator eq (plan.level i) (plan.components (plan.level i)) := by
      rw [plan.bankOperator eq _ (by omega),ite_eq_right (by omega : plan.level i≠0)]
    rw [Formula.mapRowsNeg,plan.aliasMappedOperator i hp hi u]
    simp only [Formula.mapRows,hφ,taggedMemberAt]
    exact groupedClosure parity eq hEq (plan.level i) i (plan.components (plan.level i))
      (plan.componentsScope _) R
      (fun n hn=>plan.edgeScope i hp hi n (Formula.mapRowsFree _ (groupedPhiUnary _) _ hn))
      (fun Q hQ=>(plan.componentMember _ _ Q hQ).2.2.2)
      hOp (by rw [plan.bankLength];omega) u

noncomputable def GroupPlan.least {B h} (plan : GroupPlan B h)
    (parity : GraphParity truth) (eq : Nat) (_hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (i : Nat) (F : Formula) (u : NTerm) (hi:i<B.operators.length) :
    StandardProof (plan.bank eq) truth
      ([.row i u false,B.closureFailure i F,F.at u].map (Formula.mapRows (groupedPhi plan.level))) := by
  let φ:=groupedPhi plan.level
  by_cases h0:i=0
  · subst i
    have hB0:=plan.bankOperator eq 0 (by omega)
    simp only [ite_true] at hB0
    have hop : (B.operator 0).mapRows φ=(plan.bank eq).operator 0:=by rw [plan.base,groupedMapHistory,hB0]
    simp only [List.map_cons,List.map_nil,←Formula.mapRowsAt _ (groupedPhiUnary _)]
    rw [Formula.mapRowsClosureFailure φ (groupedPhiUnary _) B (plan.bank eq) 0 0 rfl
      (groupedPhiOthers plan.level) hop]
    exact .least _ _ _ (by rw [plan.bankLength];omega)
  · have hp:0<i:=by omega
    have hb:=plan.bounds i hp hi
    have hφ:φ i=taggedMember (plan.level i) i (.var 0) := by
      cases i with
      | zero=>omega
      | succ i=>simp [φ,groupedPhi,Nat.max_eq_right (by omega : 1≤plan.level (i+1))]
    let R:=(plan.edge i).mapRows φ
    let M:=F.mapRows φ
    have hOp : (plan.bank eq).operator (plan.level i)=groupOperator eq (plan.level i) (plan.components (plan.level i)) := by
      rw [plan.bankOperator eq _ (by omega),ite_eq_right (by omega : plan.level i≠0)]
    have cf : B.closureFailure i F=(relationPersistent (plan.edge i) F.neg).neg := by
      rw [←relationFailure i (plan.edge i) F.neg (plan.edgeExact i hp hi) (plan.edgeLower i hp hi),
          Formula.neg_neg,Formula.neg_neg]
    rw [cf]
    simp only [List.map_cons,List.map_nil,Formula.mapRowsNeg,Formula.mapRows]
    rw [show groupedPhi plan.level i=taggedMember (plan.level i) i (.var 0) from hφ,
      taggedMemberAt, mapRowsPersistent _ (groupedPhiUnary _), Formula.mapRowsNeg,
      ←Formula.mapRowsAt _ (groupedPhiUnary _)]
    have d:=groupedLeast (B:=plan.bank eq) parity eq (plan.level i) i (plan.components (plan.level i))
      (plan.componentsScope _) R M.neg
      (fun n hn=>plan.edgeScope i hp hi n (Formula.mapRowsFree _ (groupedPhiUnary _) _ hn))
      (plan.componentIn i hp hi) (plan.componentsLower _) hOp (by rw [plan.bankLength];omega) u
    unfold ND.Derives at d
    simp only [Formula.at,Formula.neg_subst,Formula.neg_neg,List.map_cons,List.map_nil] at d
    exact .weaken (by simp [Sequent.Sub,R,M,φ,Formula.at,Formula.neg] <;> grind) d

noncomputable def GroupPlan.rowMap {B h} (plan : GroupPlan B h)
    (parity : GraphParity truth) (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) :
    SourceRowMap B (plan.bank eq) truth where
  φ:=groupedPhi plan.level
  unary:=groupedPhiUnary _
  eqSymbol:=eq
  eqParity:=hEq
  closure:=plan.closure parity eq hEq
  least:=fun i F u hi=>some (plan.least parity eq hEq i F u hi)

/-- Every actual source proof transports to the grouped dependency
bank, with its complete unrestricted leastness language. -/
noncomputable def GroupPlan.transport {B h} (plan : GroupPlan B h)
    (parity : GraphParity truth) (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    {Γ : Sequent} (d : StandardProof B truth Γ) :
    StandardProof (plan.bank eq) truth (Γ.map (Formula.mapRows (groupedPhi plan.level))) := by
  let M:=plan.rowMap parity eq hEq
  exact (d.mapRows M).get (StandardProof.mapRowsSome M (fun _=>true)
    (fun _ _ _ _ _=>rfl) d (allLeastAllowed d))

#print axioms GroupPlan.transport
end ParameterFreeReaders.Buchholz.ID.Candidates
