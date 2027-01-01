import OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy.RecFiber

/-! Literal arithmetic base/step formulas of the least-closed-set
recursion representation, using the independently proved beta graphs. -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream (p2 p3)
variable {T:Form→Prop}{Γ:List Form}
attribute [local irreducible] graph graphValueCheck
private theorem checkGraphEq {k:Nat}(p:PR k)(ts:Fin k→Term) :
    (Relation.check p).compile ts=graph p ts (.num 1):=by unfold Relation.compile graph; rfl

def baseRow (q:PR 2)(X m:Nat):Relation (m+1):=
  .mem X (.comp q (p2 .zero (.proj 0)))
def baseBody (q:PR 2)(X:Nat){m:Nat}(b:PR m):Relation (m+1):=
  .imp (.check (graphValueCheck b)) (baseRow q X m)
def baseFormula (q:PR 2)(X:Nat){m:Nat}(b:PR m):Relation m:=.all (baseBody q X b)
def stepOld (q:PR 2)(X m:Nat):Relation (m+3):=
  (Relation.mem X q).project (p2 2 1)
def stepNext (q:PR 2)(X m:Nat):Relation (m+3):=
  .mem X (.comp q (p2 (inc (.proj 2)) (.proj 0)))
def stepBody (q:PR 2)(X:Nat){m:Nat}(s:PR (m+2)):Relation (m+3):=
  .imp (.and (stepOld q X m) (.check (graphValueCheck s))) (stepNext q X m)
def stepFormula (q:PR 2)(X:Nat){m:Nat}(s:PR (m+2)):Relation m:=.all (.all (.all (stepBody q X s)))

theorem baseRowRead (q:PR 2)(X:Nat){m:Nat}(r:Term)(ts:Fin m→Term):
    D T Γ ((baseRow q X m).compile (Fin.cases r ts))↔
    D T Γ ((Relation.mem X q).compile (p2 .zero r)):=by
  let ps:Fin 2→PR (m+1):=p2 .zero (.proj 0)
  let us:Fin (m+1)→Term:=Fin.cases r ts
  have h:∀ i,D T Γ (graph (ps i) us (p2 .zero r i)):=by
    intro i
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) i
    · unfold ps p2 graph
      exact eqRefl _
    · unfold ps p2 graph us
      exact eqRefl _
  exact memCompValues q ps us (p2 .zero r) X h

theorem stepOldRead (q:PR 2)(X:Nat){m:Nat}(i r z:Term)(ts:Fin m→Term):
    D T Γ ((stepOld q X m).compile (Fin.cases z (Fin.cases r (Fin.cases i ts))))↔
    D T Γ ((Relation.mem X q).compile (p2 i r)):=by
  let us:Fin (m+3)→Term:=Fin.cases z (Fin.cases r (Fin.cases i ts))
  have h:=projectRead (T:=T) (Γ:=Γ) (.mem X q) (p2 (2:Fin (m+3)) 1) us
  have e:(fun j=>us (p2 (2:Fin (m+3)) 1 j))=p2 i r:=by
    funext j
    exact Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j
  rw [e] at h
  exact h

theorem stepNextRead (q:PR 2)(X:Nat){m:Nat}(i r z:Term)(ts:Fin m→Term):
    D T Γ ((stepNext q X m).compile (Fin.cases z (Fin.cases r (Fin.cases i ts))))↔
    D T Γ ((Relation.mem X q).compile (p2 (.succ i) z)):=by
  let ps:Fin 2→PR (m+3):=p2 (inc (.proj 2)) (.proj 0)
  let us:Fin (m+3)→Term:=Fin.cases z (Fin.cases r (Fin.cases i ts))
  have h:∀ j,D T Γ (graph (ps j) us (p2 (.succ i) z j)):=by
    intro j
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) j
    · change D T Γ (graph (inc (.proj 2)) us (.succ i))
      apply graphCompIntro .succ (fun _=>.proj 2) us (fun _=>i)
      · intro k;unfold graph us;exact eqRefl _
      · unfold graph;exact eqRefl _
    · unfold ps p2 graph us
      exact eqRefl _
  exact memCompValues q ps us (p2 (.succ i) z) X h

theorem baseFormulaRead (q:PR 2)(X:Nat){m:Nat}(b:PR m)(ts:Fin m→Term)(r:Term)
    (base:D T Γ ((baseFormula q X b).compile ts))(g:D T Γ (graph b ts r)):
    D T Γ ((Relation.mem X q).compile (p2 .zero r)):=by
  have h:=allCompileElim (baseBody q X b) ts r base
  change D T Γ (.imp ((Relation.check (graphValueCheck b)).compile (Fin.cases r ts)) _) at h
  rw [checkGraphEq] at h
  exact (baseRowRead q X r ts).mp (mp h ((graphValueCheckRead b ts r).mp g))

theorem stepFormulaRead (q:PR 2)(X:Nat){m:Nat}(s:PR (m+2))(ts:Fin m→Term)(i r z:Term)
    (step:D T Γ ((stepFormula q X s).compile ts))
    (old:D T Γ ((Relation.mem X q).compile (p2 i r)))
    (g:D T Γ (graph s (Fin.cases r (Fin.cases i ts)) z)):
    D T Γ ((Relation.mem X q).compile (p2 (.succ i) z)):=by
  have a:=allCompileElim (.all (.all (stepBody q X s))) ts i step
  have b:=allCompileElim (.all (stepBody q X s)) (Fin.cases i ts) r a
  have c:=allCompileElim (stepBody q X s) (Fin.cases r (Fin.cases i ts)) z b
  let us:Fin (m+3)→Term:=Fin.cases z (Fin.cases r (Fin.cases i ts))
  change D T Γ (.imp (.and ((stepOld q X m).compile us) ((Relation.check (graphValueCheck s)).compile us)) _) at c
  rw [checkGraphEq] at c
  exact (stepNextRead q X i r z ts).mp (mp c ((under T Γ).and_intro ((stepOldRead q X i r z ts).mpr old) ((graphValueCheckRead s _ _).mp g)))

#print axioms baseFormulaRead
#print axioms stepFormulaRead
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Legacy
