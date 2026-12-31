import OrdinalAnalysisAdaptersOrbitPositionsTyped436.TreeFoldRepresentation
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
universe u v
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

theorem lSuccFnBeta (x : Tm g Δ Γ L) : Red (lSuccFn.app x).term (lSucc x).term := by
  refine (beta L _ _).trans ?_
  simp [lSucc,lAbstract,lFold,lHandlersIn,lInsert,Values.apply,Tm.gen,Tm.lam,Tm.app,Tm.spec,Tm.var,Tm.weakType,Tm.rename,Term.plug,Term.sub,Term.upSub,Term.ren,upRen,Term.tyRen,termRen_comp,Nat.add_assoc]
  exact .refl _
theorem lNumFnBeta (f : Tm g Δ Γ (.arr CN L)) : Red (lNumFn.app f).term (lNum f).term := by
  refine (beta (.arr CN L) _ _).trans ?_
  simp [lNum,lAbstract,lFold,lHandlersIn,lInsert,Values.apply,Values.weak,Tm.gen,Tm.lam,Tm.app,Tm.spec,Tm.var,Tm.weak,Tm.weakType,Tm.rename,Term.plug,Term.sub,Term.upSub,Term.ren,upRen,Term.tyRen,termRen_comp,Nat.add_assoc]
  exact .refl _
theorem lHighFnBeta (tag : Tm g Δ Γ CN) (f : Tm g Δ Γ (.arr W L)) :
    Red ((lHighFn.app tag).app f).term (lHigh tag f).term := by
  refine (Red.appL (beta CN _ _) f.term).trans ?_
  simp [lHigh,lAbstract,lFold,lHandlersIn,lInsert,Values.apply,Values.weak,Tm.gen,Tm.lam,Tm.app,Tm.spec,Tm.var,Tm.weak,Tm.weakType,Tm.rename,Term.plug,Term.sub,Term.upSub,Term.ren,upRen,Term.tyRen,termRen_comp,Nat.add_assoc]
  refine (beta (.arr W L) _ _).trans ?_
  simp [Term.plug,Term.sub,Term.upSub,Term.ren,upRen,Term.tyRen,termRen_comp,termSubRen,termSubId,Nat.add_assoc]
  rw [termRen_tyRen,termSubRen]
  have e : (fun i => ((match i+1 with | 0=>f.term | n+1=>Term.var n).tyRen (·+1)).ren (·+4)) = (fun i => Term.var (i+4)) := by
    funext i; rfl
  rw [e,termSubVarRen]
  exact .refl _

namespace Abstract
open NativeLongAsk.ParametricPR.Typed (cn)
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : Occurrences I lt g) [DecidableEq I] [DecidableRel lt]

def addTarget (a : I) (x : ClassTree wf a) : Target wf a (ClassTree wf a) :=
  ⟨x,ClassTree.succ wf,ClassTree.num wf,fun b=>ClassTree.high wf b.property⟩

theorem addTargetEq {a : I} (x : ClassTree wf a) (t : RawTree {b:I // lt b a} (fun b=>ClassTree wf b.val)) :
    (addTarget wf a x).fold wf t = ClassTree.roll wf (RawTree.add (x.unroll wf) t) := by
  induction t with
  | zero => exact (ClassTree.rollUnroll wf x).symm
  | succ t ih =>
    change ClassTree.succ wf ((addTarget wf a x).fold wf t) = _
    rw [ih]
    simp [ClassTree.succ,RawTree.add]
  | num f ih =>
    change ClassTree.num wf (fun n=>(addTarget wf a x).fold wf (f n)) = _
    simp only [ClassTree.num,RawTree.add,ih,ClassTree.unrollRoll]
  | high b f ih =>
    change ClassTree.high wf b.property (fun t=>(addTarget wf a x).fold wf (f t)) = _
    simp only [ClassTree.high,RawTree.add,ih,ClassTree.unrollRoll]

/-- Actual pure L addition preserves its class-tree interpretation,
including the higher callbacks on all represented smaller-class trees. -/
theorem addRep {a : I} {x y : ClosedTm g L} {u v : ClassTree wf a}
    (hx : TreeRep wf sys a x u) (hy : TreeRep wf sys a y v) : TreeRep wf sys a (lAdd x y) (ClassTree.add wf u v) := by
  let alg : FoldAlgebra wf sys a (ClassTree wf a) L (addTarget wf a u) := {
    hR := LG _ _
    z := x
    s := lSuccFn
    n := lNumFn
    h := lHighFn
    rep := TreeRep wf sys a
    conversion := fun e h => (treeConv wf sys e _).mpr h
    zeroLaw := hx
    succLaw := fun x v h=>(treeConv wf sys ((lSuccFnBeta x).pureConv (lSuccFn.app x).pure) _).mpr (repSucc wf sys h)
    numLaw := fun f ts h=>(treeConv wf sys ((lNumFnBeta f).pureConv (lNumFn.app f).pure) _).mpr (repNum wf sys h)
    highLaw := fun b k f ts hk h=>(treeConv wf sys ((lHighFnBeta k f).pureConv ((lHighFn.app k).app f).pure) _).mpr
      (repHigh wf sys b.property hk h) }
  have h := foldRepRaw wf sys alg (v.unroll wf) y ((treeRaw wf sys a y v).mp hy)
  rw [addTargetEq] at h
  exact h

#print axioms addRep
end Abstract
end NativeLongAsk.IterativeCollapseTerms
