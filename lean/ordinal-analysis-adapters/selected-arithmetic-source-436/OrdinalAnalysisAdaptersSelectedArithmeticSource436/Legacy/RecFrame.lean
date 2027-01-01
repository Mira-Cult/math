import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.CompFrame
import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.PairProgram

/-! Match the reserved-name old recursion frame with the beta body
formulas and the exact polynomial pairing. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation LogicCommon.Hilbert
open Aperture.Bridge hiding graph
open OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream (p2)
variable {T:Form→Prop}
attribute [local irreducible] graph graphValueCheck
private theorem checkGraphEq {k:Nat}(p:PR k)(ts:Fin k→Term) :
    (Relation.check p).compile ts=graph p ts (.num 1):=by unfold Relation.compile graph; rfl

theorem graphCheckEqv {m:Nat}(p:PR m)(ts:Fin m→Term)(out:Term):
    Eqv T ((Relation.check (graphValueCheck p)).compile (Fin.cases out ts)) (graph p ts out):=by
  rw [checkGraphEq]
  exact Eqv.ofRules (fun _ h=>(graphValueCheckRead p ts out).mpr h) (fun _ h=>(graphValueCheckRead p ts out).mp h)

theorem squareMemEqv (X:Nat)(i r:Term):Eqv T
    ((Relation.mem X squareProgram).compile (p2 i r)) (.mem (squarePair i r) X):=
  Eqv.ofRules (fun _ d=>(memCompileValue squareProgram (p2 i r) X (squarePair i r) (squareProgramGraph i r)).mp d)
    (fun _ d=>(memCompileValue squareProgram (p2 i r) X (squarePair i r) (squareProgramGraph i r)).mpr d)

def namedBase {m:Nat}(lo X:Nat)(b:PR m)(ts:Fin m→Term):Form:=
  .all0 lo (.imp (graph b ts (.var lo)) (.mem (squarePair .zero (.var lo)) X))
def namedStep {m:Nat}(lo X:Nat)(s:PR (m+2))(ts:Fin m→Term):Form:=
  let i:=Term.var lo
  let r:=Term.var (lo+1)
  let z:=Term.var (lo+2)
  .all0 lo (.all0 (lo+1) (.all0 (lo+2) (.imp (.and (.mem (squarePair i r) X)
    (graph s (Fin.cases r (Fin.cases i ts)) z)) (.mem (squarePair (.succ i) z) X))))
def namedLeast {m:Nat}(lo X:Nat)(b:PR m)(s:PR (m+2))(ts:Fin m→Term)(i r:Term):Form:=
  .all1 X (.imp (.and (namedBase lo X b ts) (namedStep lo X s ts)) (.mem (squarePair i r) X))

theorem renameAllEqv {m:Nat}(r:Relation (m+1))(ts:Fin m→Term)(y:Nat)(hy:∀ i,y∉(ts i).vars):
    Eqv T ((Relation.all r).compile ts) (.all0 y (r.compile (Fin.cases (.var y) ts))):=
  Eqv.ofRules (fun _ h=>(compileAllRename r ts y hy).mpr h) (fun _ h=>(compileAllRename r ts y hy).mp h)

theorem baseNamedEqv {m:Nat}(lo X:Nat)(b:PR m)(ts:Fin m→Term)(ht:∀ i,∀ v∈(ts i).vars,v<lo):
    Eqv T ((baseFormula squareProgram X b).compile ts) (namedBase lo X b ts):=by
  have h:=renameAllEqv (T:=T) (baseBody squareProgram X b) ts lo (fun i e=>Nat.lt_irrefl _ (ht i _ e))
  have row:Eqv T ((baseRow squareProgram X m).compile (Fin.cases (.var lo) ts))
        ((Relation.mem X squareProgram).compile (p2 .zero (.var lo))) :=
    Eqv.ofRules (fun _ d=>(baseRowRead squareProgram X (.var lo) ts).mp d)
      (fun _ d=>(baseRowRead squareProgram X (.var lo) ts).mpr d)
  exact h.trans (((graphCheckEqv b ts (.var lo)).imp (row.trans (squareMemEqv X .zero (.var lo)))).all0 lo)

theorem stepNamedEqv {m:Nat}(lo X:Nat)(s:PR (m+2))(ts:Fin m→Term)(ht:∀ i,∀ v∈(ts i).vars,v<lo):
    Eqv T ((stepFormula squareProgram X s).compile ts) (namedStep lo X s ts):=by
  let i:=Term.var lo
  let r:=Term.var (lo+1)
  let z:=Term.var (lo+2)
  let u:Fin (m+1)→Term:=Fin.cases i ts
  let v:Fin (m+2)→Term:=Fin.cases r u
  let w:Fin (m+3)→Term:=Fin.cases z v
  have h1:=renameAllEqv (T:=T) (.all (.all (stepBody squareProgram X s))) ts lo
    (fun i h=>Nat.lt_irrefl _ (ht i _ h))
  have f1:∀ k:Fin (m+1),lo+1∉(u k).vars:=by
    intro k
    refine Fin.cases ?_ (fun j h=>by have :=ht j _ h;omega) k
    simp [u,i,Term.vars]
  have h2:=renameAllEqv (T:=T) (.all (stepBody squareProgram X s)) u (lo+1) f1
  have f2:∀ k:Fin (m+2),lo+2∉(v k).vars:=by
    intro k
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k h=>by have :=ht k _ h;omega) j) k
    · simp [v,r,Term.vars]
    · change lo+2∉(Term.var lo).vars; simp [Term.vars]
  have h3:=renameAllEqv (T:=T) (stepBody squareProgram X s) v (lo+2) f2
  have old:Eqv T ((stepOld squareProgram X m).compile w) ((Relation.mem X squareProgram).compile (p2 i r)):=
    Eqv.ofRules (fun _ d=>(stepOldRead squareProgram X i r z ts).mp d)
      (fun _ d=>(stepOldRead squareProgram X i r z ts).mpr d)
  have next:Eqv T ((stepNext squareProgram X m).compile w) ((Relation.mem X squareProgram).compile (p2 (.succ i) z)):=
    Eqv.ofRules (fun _ d=>(stepNextRead squareProgram X i r z ts).mp d)
      (fun _ d=>(stepNextRead squareProgram X i r z ts).mpr d)
  have hh:=((old.trans (squareMemEqv X i r)).and (graphCheckEqv s v z)).imp
    (next.trans (squareMemEqv X (.succ i) z))
  exact h1.trans ((h2.trans ((h3.trans (hh.all0 (lo+2))).all0 (lo+1))).all0 lo)

theorem leastNamedEqv {m:Nat}(lo X:Nat)(b:PR m)(s:PR (m+2))(ts:Fin m→Term)(i r:Term)
    (ht:∀ j,∀ v∈(ts j).vars,v<lo):
    Eqv T (leastBeta squareProgram X b s ts i r) (namedLeast lo X b s ts i r):=
  (((baseNamedEqv lo X b ts ht).and (stepNamedEqv lo X s ts ht)).imp (squareMemEqv X i r)).all1 X

private theorem imageNoSet {m:Nat}(q:PR 2)(p:PR (m+1))(ts:Fin (m+1)→Term)(X:Nat):
    X∉((recImage q p).compile ts).freeSetVars:=by
  simp [recImage,imageBody,imageGraph,imagePair,Relation.ex,Relation.and,Relation.project,Relation.compile,
    Form.freeSetVars,L2Logic.ofPA_freeSetVars_nil]

theorem leastBetaEqv {m:Nat}(X:Nat)(b:PR m)(s:PR (m+2))(ts:Fin m→Term)(i r:Term):
    Eqv T (leastBeta squareProgram X b s ts i r) (graph (.recN b s) (Fin.cases i ts) r):=by
  let A:=leastBeta squareProgram X b s ts i r
  let B:=graph (.recN b s) (Fin.cases i ts) r
  have free:X∉A.freeSetVars:=by simp [A,leastBeta,Form.freeSetVars]
  have fB:X∉B.freeSetVars:=graphFreshSet _ _ _ _
  let x:=bound ts .zero
  have nx:∀ j,x∉(ts j).vars:=fun j h=>Nat.lt_irrefl _ (boundArg ts .zero _ _ h)
  constructor
  · apply introImp
    exact leastToBeta squareProgram X x b s ts i r (by simpa using free)
      (imageNoSet _ _ _ _) nx (squareProgramInjective T) (hyp (by simp))
  · apply introImp
    exact betaToLeast squareProgram X b s ts i r (by simpa using fB) (hyp (by simp))

#print axioms leastNamedEqv
#print axioms leastBetaEqv
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
