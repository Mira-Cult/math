import FiniteOrderAnalysis.ArithmeticGraph.ArithmeticPi2

namespace Aperture.Names.Mixed.Numerics.ArithmeticSyntax
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section

def arithmeticGraph {n : Nat} (p : PR n) (xs : Terms n) (y : NumTm) : Fm :=
  (graph p (fun i=>.var i.succ) (.var 0)).raw (terms y xs)

theorem arithmeticGraphOnly {n : Nat} (p : PR n) (xs : Terms n) (y : NumTm) :
    ArithmeticOnly (arithmeticGraph p xs y) := CF.rawArithmetic _ _

theorem arithmeticGraphTruth {n : Nat} (p : PR n) (B : Base) (xs : Terms n) (y : NumTm) :
    B.table.truth (arithmeticGraph p xs y) ↔ Graph B.table p xs y := by
  unfold arithmeticGraph
  rw [CF.truthExact]
  have e := graphExact (B:=B) p (fun i=>CT.var i.succ) (CT.var 0) (lit B ∘ terms y xs)
  rw [liftArgs] at e
  change CF.holds (addArg (lit B y) (lit B ∘ xs)) _ ↔
    eval B p (fun i=>lit B (xs i))=lit B y at e
  rw [liftArgs]
  exact e.trans correct.symm

theorem arithmeticGraphAssign {n : Nat} (p : PR n) (xs : Terms n) (y : NumTm)
    (r : Assign.Map) :
    Assign.fm r (arithmeticGraph p xs y)=arithmeticGraph p (Assign.num r.nv ∘ xs) (Assign.num r.nv y) := by
  unfold arithmeticGraph
  rw [CF.assign]
  have e : Assign.num r.nv ∘ terms y xs=terms (Assign.num r.nv y) (Assign.num r.nv ∘ xs) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [e]

#print axioms arithmeticGraphTruth
#print axioms arithmeticGraphAssign
end
end Aperture.Names.Mixed.Numerics.ArithmeticSyntax
