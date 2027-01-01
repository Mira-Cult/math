import OrdinalAnalysisAdaptersGroundReader436.RestrictedTupleTie
import OrdinalAnalysisAdaptersGroundReader436.RestrictedGeneralTail
/-! Uniform one-coordinate projection of actual lexicographic relation
edges. A tail edge retains the exact literal PR graph and equality with
the old decoded tail; it is not silently replaced by host comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace Ground.Tuple.Edge
open L2Logic.L2 L2Logic.RCA0 L2Logic.RCA0.Context LogicCommon.Hilbert
open L2Logic.ACA0.PRWellFoundedness
open L2Logic.ACA0.Context (graph graphFreeFresh compileScope)
open L2Logic.CodedOmega (pairFormula)
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation (PositiveComp)
open TraceArithmetic (assumeF obtainEx safe)

def projectedHead (y : Term) := Form.ex0 13 (.and (.lt (v 13) (v 6))
  (.ex0 10 (pairFormula (v 13) (v 10) y)))
def projectedTail (p : PR 2) (y : Term) := Form.ex0 16 (.ex0 17
  (.and (.and (pairFormula (v 6) (v 16) y) (.eq (v 17) (v 7)))
    (graph p (pairTerms (v 16) (v 17)) (.num 1))))
def lexDrop (p : PR 2) (y x : Term) := Form.all0 6 (.all0 7
  (.imp (pairFormula (v 6) (v 7) x)
    (.or (projectedHead y) (projectedTail p y))))

private theorem valFresh (p : PR 2) (k x : Nat) (a : x≠1) (b : x≠2) (c : x≠k) :
    x∉(value p k).freeNumVars := by
  apply graphFreeFresh (compileScope p)
  · intro i
    have e : i=0 ∨ i=1 := by omega
    rcases e with rfl|rfl
    · change x∉(v 2).vars; simpa [Term.vars,v] using b
    · change x∉(v 1).vars; simpa [Term.vars,v] using a
  · simpa [Term.vars,v] using c

private theorem headProjected : D [] (.imp oldPair (.imp (strict leadY leadX) (projectedHead (v 2)))) := by
  apply assumeF
  intro current
  apply assumeF
  intro head
  apply obtainEx head _ (by decide)
  · intro e
    apply obtainEx e _ (by decide)
    · intro h
      have prev := mp (mp (lift actualFirstX) (more _ (more _ (more _ current)))) (right (left h))
      have lt := mp (ltRwRight _ prev) (right h)
      exact ex0Self 13 (pair lt (mp (lift actualFirstY) (left (left h))))
    · simp [strict,Form.ex0,Form.freeNumVars]
      decide
  · simp [strict,Form.ex0,Form.freeNumVars]
    decide

private theorem tailProjected (p : PR 2) (hp : PositiveComp p) :
    D [] (.imp oldPair (.imp (.and (returns (distance leadY leadX) 14 .zero)
      (returns (tails p) 15 (.num 1))) (projectedTail p (v 2)))) := by
  apply assumeF
  intro current
  apply assumeF
  intro tie
  have t := mp (lift (generalContinuation p hp)) (right tie)
  have f (k : Nat) (big : 15<k) :
      k∉(Form.and (returns (distance leadY leadX) 14 .zero)
        (returns (tails p) 15 (.num 1))).freeNumVars := by
    simp [Form.and,returns,Form.ex0,Form.freeNumVars,Term.vars,Term.num,v,
      valFresh _ 14 k (by omega) (by omega) (by omega),
      valFresh _ 15 k (by omega) (by omega) (by omega),
      show k ≠ 14 by omega,show k ≠ 15 by omega]
  apply obtainEx t _ (by simp [projectedTail,Form.ex0,Form.freeNumVars])
  · intro e
    apply obtainEx e _ (by simp [projectedTail,Form.ex0,Form.freeNumVars])
    · intro h
      have prev := mp (mp (lift actualSecondX) (more _ (more _ (more _ current)))) (right (left h))
      have decoded := mp (mp (mp (lift actualTie)
        (more _ (more _ (more _ current)))) (more _ (more _ (left tie)))) (left (left h))
      exact ex0Self 16 (ex0Self 17 (pair (pair decoded prev) (right h)))
    · simp only [List.nil_append,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.mem_append,not_or]
      exact ⟨⟨by decide,f 17 (by decide)⟩,by simp [tailRelation,Form.ex0,Form.freeNumVars]⟩
  · simp only [List.nil_append,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.mem_append,not_or]
    exact ⟨by decide,f 16 (by decide)⟩

/-- Actual one-level projection, uniformly for the chosen arithmetic
relation syntax. The tail graph output is one at its literal variables. -/
theorem readLexDrop (p : PR 2) (hp : PositiveComp p) : Derives false
    (.imp (rel (lex p) (v 2) (v 1)) (lexDrop p (v 2) (v 1))) := by
  change D [] _
  apply assumeF
  intro relEdge
  apply gen0 _ (by
    intro f h; obtain rfl:=List.mem_singleton.mp h
    apply graphFreeFresh (compileScope (lex p))
    · intro i
      have e : i=0∨i=1 := by omega
      rcases e with rfl|rfl <;> decide
    · decide)
  apply gen0 _ (by
    intro f h; obtain rfl:=List.mem_singleton.mp h
    apply graphFreeFresh (compileScope (lex p))
    · intro i
      have e : i=0∨i=1 := by omega
      rcases e with rfl|rfl <;> decide
    · decide)
  apply assumeF
  intro current
  have cases := mp (lift (lexSplit p)) (more oldPair relEdge)
  exact mp ((under _).or_elim
    (TraceArithmetic.assumeF (fun h=>(under _).or_inl (mp (mp (lift headProjected) (more _ current)) h)))
    (TraceArithmetic.assumeF (fun h=>(under _).or_inr (mp (mp (lift (tailProjected p hp)) (more _ current)) h)))) cases

theorem readNextLexDrop (n : Nat) : Derives false
    (.imp (rel (predicate (n+1)) (v 2) (v 1)) (lexDrop (predicate n) (v 2) (v 1))) :=
  readLexDrop _ (predicatePositive n)

#print axioms readLexDrop
#print axioms readNextLexDrop
end Ground.Tuple.Edge
