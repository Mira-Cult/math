import ParameterFreeReaders.BuchholzIDCandidateFormulaTransport
import ParameterFreeReadersCoding.RuntimeCode
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.Code Aperture.KB

/-- The predicate symbols are assigned disjoint, explicit numerical
identifiers. The accessibility row uses the literal dispatch function. -/
def runtimeSymbols (row base : Nat) : RuntimeSymbols where
  stepRow:=row
  numeral:=base
  lambda:=base+1
  poly:=base+2
  ret:=base+3
  call:=base+4
  eval:=base+5
  openCall:=base+6

def eqGraph {n : Nat} (a b : PR n) : PR n := eqIf a b (inc .zero) .zero

def numeralShapePR : PR 1 := eqGraph (.proj 0) (mk 0 [field 1 (.proj 0)])
def lambdaShapePR : PR 1 := eqGraph (.proj 0) (mk 1 [field 1 (.proj 0),field 2 (.proj 0)])
def polyShapePR : PR 1 := eqGraph (.proj 0) (mk 2 [field 1 (.proj 0),field 2 (.proj 0)])

def retGraphPR : PR 3 := eqGraph (.proj 2) (mk 1 [.proj 0,.proj 1])
def callGraphPR : PR 4 := eqGraph (.proj 3) (mk 2 [.proj 0,.proj 1,.proj 2])
def evalGraphPR : PR 4 := eqGraph (.proj 3) (mk 0 [.proj 0,.proj 1,.proj 2])
def openGraphPR : PR 3 := eqGraph (.proj 2) (mk 0 [field 1 (.proj 0),field 2 (.proj 0),.proj 1])

/-- Literal labelled transition graph (child,parent,label), over the
actual runtimePR and raw configuration codes. No assumed termination. -/
def stepGraphPR (p : PR 3) : PR 3 :=
  eqGraph (two (runtimePR p) (.proj 1) (.proj 2)) (inc (.proj 0))

/-- Each arithmetical graph predicate above has the advertised exact
numerical graph, including invalid codes (the formulas never rely on
an unproved host parser). -/
theorem eqGraphExact {n : Nat} (a b : PR n) (xs : Fin n→Nat) :
    (eqGraph a b).eval xs=1 ↔ a.eval xs=b.eval xs := by
  simp [eqGraph,runEq,runInc,PR.eval]

theorem retGraphExact (v k c : Nat) :
    retGraphPR.eval (cons v (cons k (cons c Fin.elim0)))=1 ↔ c=pack [1,v,k] := by
  rw [retGraphPR,eqGraphExact,mkEval]; rfl

theorem callGraphExact (v a k c : Nat) :
    callGraphPR.eval (cons v (cons a (cons k (cons c Fin.elim0))))=1 ↔ c=pack [2,v,a,k] := by
  rw [callGraphPR,eqGraphExact,mkEval]; rfl

theorem evalGraphExact (t e k c : Nat) :
    evalGraphPR.eval (cons t (cons e (cons k (cons c Fin.elim0))))=1 ↔ c=pack [0,t,e,k] := by
  rw [evalGraphPR,eqGraphExact,mkEval]; rfl

theorem openGraphExact (v k c : Nat) :
    openGraphPR.eval (cons v (cons k (cons c Fin.elim0)))=1 ↔
      c=pack [0,((unpack v)[1]?).getD 0,((unpack v)[2]?).getD 0,k] := by
  rw [openGraphPR,eqGraphExact,mkEval]
  simp only [List.map_cons,List.map_nil,fieldEval,PR.eval]
  rfl

theorem stepGraphExact (p : PR 3) (c x d : Nat) :
    (stepGraphPR p).eval (cons c (cons x (cons d Fin.elim0)))=1 ↔
      test (runtimePR p) x d=c+1 := by
  rw [stepGraphPR,eqGraphExact,runTwo,runInc]
  rfl

/-- Positive row operator for configurations, quantifying literally over
both possible child and label.  No enumeration of typed proofs. -/
def configOperator (i step : Nat) : Formula :=
  .all (.all (.disj (.arith step [.var 0,.var 2,.var 1] false) (.row i (.var 0) true)))
theorem configOperatorPositive (i step : Nat) : (configOperator i step).pos i := by
  simp [configOperator,Formula.pos]

#print axioms retGraphExact
#print axioms stepGraphExact
#print axioms configOperatorPositive
end ParameterFreeReaders.Buchholz.ID.Candidates
