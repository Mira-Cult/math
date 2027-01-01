import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleComparisonHelpers
/-! Actual source comparison of recursively decoded tuples. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
namespace Ground.Tuple.Edge
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.PRWellFoundedness
open L2Logic.ACA0.Context (graph graphFreeFresh compileScope safeVarOfNoBind boundNums boundNums_subst substNumFresh)
open L2Logic.CodedOmega (pairFormula)
open L2Logic.RCA0.Least.TupleRows (coord aux body coords auxs bodyFresh coordsMem auxsMem)
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open PALogic.PAControls (maxVar le_maxVar)
open TraceArithmetic (assumeF obtainEx)
def floor : Nat→Nat
  | 0 => 0
  | n+1 => max (floor n+2) (maxVar (boundNums (lexDrop (predicate n) (v 2) (v 1))))
def headAt (c y : Term) := Form.ex0 13 (.and (.lt (v 13) c)
  (.ex0 10 (pairFormula (v 13) (v 10) y)))
def tailAt (p : PR 2) (c a y : Term) := Form.ex0 16 (.ex0 17
  (.and (.and (pairFormula c (v 16) y) (.eq (v 17) a))
    (graph p (pairTerms (v 16) (v 17)) (.num 1))))
private theorem special (n j : Nat) (hj : floor (n+1) ≤ j) :
    Derives false (.imp (lexDrop (predicate n) (v 2) (v 1))
      (.imp (pairFormula (v (coord j)) (v (aux j)) (v 1))
        (.or (headAt (v (coord j)) (v 2))
          (tailAt (predicate n) (v (coord j)) (v (aux j)) (v 2))))) := by
  have b : maxVar (boundNums (lexDrop (predicate n) (v 2) (v 1))) ≤ j :=
    le_trans (Nat.le_max_right _ _) hj
  have noC : coord j ∉ boundNums (lexDrop (predicate n) (v 2) (v 1)) := by
    intro h; have v := le_maxVar h; simp [coord] at v; omega
  have noA : aux j ∉ boundNums (lexDrop (predicate n) (v 2) (v 1)) := by
    intro h; have v := le_maxVar h; simp [aux] at v; omega
  change D [] _
  apply assumeF
  intro d
  change D [_] (Form.all0 6 _) at d
  have c := all0Elim d (v (coord j)) (safeVarOfNoBind _ _ _ (fun h=>noC (List.mem_cons_of_mem _ h)))
  have a := all0Elim c (v (aux j)) (safeVarOfNoBind _ _ _ (by
    rw [boundNums_subst]
    intro h
    exact noA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))))
  have fresh (x : Nat) (hx : x=6 ∨ x=7) :
      x∉(graph (predicate n) (pairTerms (v 16) (v 17)) (.num 1)).freeNumVars := by
    apply graphFreeFresh (compileScope (predicate n))
    · intro i
      have e : i=0∨i=1 := by omega
      rcases e with h|h
      · rw [h]; change x∉(v 16).vars; simp [v,Term.vars]; omega
      · rw [h]; change x∉(v 17).vars; simp [v,Term.vars]; omega
    · simp [Term.num,Term.vars]
  simpa [lexDrop,projectedHead,projectedTail,headAt,tailAt,Form.all0,Form.ex0,
    Form.or,Form.and,Form.subst0,pairFormula,Term.subst,v,
    substNumFresh _ _ _ (fresh 6 (by decide)),substNumFresh _ _ _ (fresh 7 (by decide)),
    show coord j≠7 by simp [coord]; omega] using a

private theorem lowBody (n j : Nat) (t : Term) (x : Nat) (hx : x<20) (ht : x∉t.vars) :
    x∉(body n j t).freeNumVars := by
  apply bodyFresh _ _ _ _ ht
  · intro h; obtain ⟨i,_,e⟩:=coordsMem.mp h; simp [coord] at e; omega
  · intro h; obtain ⟨i,_,e⟩:=auxsMem.mp h; simp [aux] at e; omega
private theorem lowEarlier (n j k x : Nat) (hx : x<20) :
    x∉(earlier n j k).freeNumVars := by
  induction n generalizing j k with
  | zero =>
    simp [earlier,Form.freeNumVars,v,Term.vars,show x≠coord j from by simp [coord]; omega,
      show x≠coord k from by simp [coord]; omega]
  | succ n ih =>
    simp [earlier,Form.or,Form.and,Form.freeNumVars,v,Term.vars,ih,
      show x≠coord j from by simp [coord]; omega,show x≠coord k from by simp [coord]; omega]
private theorem lowRel (n x : Nat) (h1 : x≠1) (h2 : x≠2) :
    x∉(rel (predicate n) (v 2) (v 1)).freeNumVars := by
  apply graphFreeFresh (compileScope (predicate n))
  · intro i; have e : i=0∨i=1 := by omega
    rcases e with h|h
    · rw [h]; change x∉(v 2).vars; simp [v,Term.vars,h2]
    · rw [h]; change x∉(v 1).vars; simp [v,Term.vars,h1]
  · simp [Term.num,Term.vars]

theorem compareRows (n j k : Nat) (hj : floor n≤j) (hk : floor n≤k) :
    Derives false (.imp (rel (predicate n) (v 2) (v 1))
      (.imp (body n j (v 1)) (.imp (body n k (v 2)) (earlier n j k)))) := by
  induction n generalizing j k with
  | zero =>
    change D [] _
    apply assumeF
    intro ed
    apply assumeF
    intro old
    apply assumeF
    intro new
    have l := mp (lift Ground.Tuple.edgeLt) (more (body 0 k (v 2)) (more (body 0 j (v 1)) ed))
    exact mp (ltRwRight _ (eqSymm (more _ old))) (mp (ltRwLeft _ (eqSymm new)) l)
  | succ n ih =>
    have hJ : floor n+2≤j := le_trans (Nat.le_max_left _ _) hj
    have hK : floor n+2≤k := le_trans (Nat.le_max_left _ _) hk
    have recD := L2Logic.RCA0.Rename.derives tailShift tailShiftInject
      (ih (j-2) (k-2) (by omega) (by omega))
    simp only [L2Logic.NumberRenaming.form,tailGraphRename,bodyRename,earlierRename] at recD
    have recD' : Derives false (.imp
        (graph (predicate n) (pairTerms (v 16) (v 17)) (.num 1))
        (.imp (body n (j+1) (v 17)) (.imp (body n (k+1) (v 16))
          (earlier n (j+1) (k+1))))) := by
      simpa [L2Logic.NumberRenaming.term,v,tailShift,show j-2+3=j+1 by omega,
        show k-2+3=k+1 by omega] using recD
    change D [] _
    apply assumeF
    intro ed
    apply assumeF
    intro old
    apply assumeF
    intro new
    have disj := mp (mp (lift (special n j hj))
      (mp (lift (readNextLexDrop n)) (more (body (n+1) k (v 2)) (more (body (n+1) j (v 1)) ed)))) (left (more (body (n+1) k (v 2)) old))
    have clean (x : Nat) (lo : x<20) (a : x≠1) (b : x≠2) :
        x∉(rel (predicate (n+1)) (v 2) (v 1)).freeNumVars ∧
        x∉(body (n+1) j (v 1)).freeNumVars ∧
        x∉(body (n+1) k (v 2)).freeNumVars :=
      ⟨lowRel _ _ a b,lowBody _ _ _ _ lo (by simpa [v,Term.vars] using a),
        lowBody _ _ _ _ lo (by simpa [v,Term.vars] using b)⟩
    apply mp ((under _).or_elim ?_ ?_) disj
    · apply assumeF
      intro head
      apply obtainEx head _ (lowEarlier _ _ _ _ (by decide))
      · intro h
        apply obtainEx (right h) _ (lowEarlier _ _ _ _ (by decide))
        · intro pairY
          have e := pairUnique (left (more _ (more _ (more _ new)))) pairY
          exact (under _).or_inl (mp (ltRwLeft _ (eqSymm (left e))) (left (more _ h)))
        · simp [headAt,Form.ex0,Form.and,Form.freeNumVars,clean 10 (by decide) (by decide) (by decide),
            v,coord,Term.vars,pairFormula] <;> omega
      · simp [headAt,Form.ex0,Form.and,Form.freeNumVars,clean 13 (by decide) (by decide) (by decide),
          v,coord,Term.vars,pairFormula] <;> omega
    · apply assumeF
      intro tail
      apply obtainEx tail _ (lowEarlier _ _ _ _ (by decide))
      · intro h
        apply obtainEx h _ (lowEarlier _ _ _ _ (by decide))
        · intro t
          have e := pairUnique (left (more _ (more _ (more _ new)))) (left (left t))
          have A := bodyCodeCongr n (j+1) (eqSymm (right (left t)))
            (right (more _ (more _ (more _ (more _ old)))))
          have B := bodyCodeCongr n (k+1) (right e) (right (more _ (more _ (more _ new))))
          exact (under _).or_inr (pair (left e) (mp (mp (mp (lift recD') (right t)) A) B))
        · simp [tailAt,Form.ex0,Form.and,Form.freeNumVars,clean 17 (by decide) (by decide) (by decide),
            v,coord,aux,Term.vars,pairFormula] <;> omega
      · simp [tailAt,Form.ex0,Form.and,Form.freeNumVars,clean 16 (by decide) (by decide) (by decide),
          v,coord,aux,Term.vars,pairFormula] <;> omega

#print axioms compareRows
end Ground.Tuple.Edge
