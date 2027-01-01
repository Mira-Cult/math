import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressDSetPRNames

/-! The PA graph semantics in the original definable-set arithmetic
model agrees with the actual ordinary-ID model evaluator, including
nonstandard primitive-recursion indices. The proof uses definable
induction in the given source model. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open L2Logic.ACA0.DefinableSets
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressDSetPR : Ops M := modelOps parity s
local instance instModelOpenProgressDSetPR : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "E" => ModelExpr parity s
local notation "A" => modelArithmetic parity s
local notation "P" => thresholdPred parity s
local notation "Q" => bundledRows parity s
local notation "H" => modelPAWithPredicates parity s
local notation "NA" => modelNames parity s
local notation "NS" => emptySetEnv parity s
local notation "NR" => modelNamesRepeated parity s

theorem paEvalEq {k : Nat} (p : PR k) (xs : Fin k→M) : paEval parity s p xs=eval p xs := by
  induction p with
  | zero=>rw [paEvalZero parity s,Equations.zero]
  | succ=>
    have he : xs=push (xs 0) Fin.elim0 := funext (fun j=>Fin.cases rfl (fun i=>Fin.elim0 i) j)
    rw [he,paEvalSucc parity s]
    rfl
  | proj i=>rw [paEvalProj parity s,Equations.proj]
  | comp f gs ih jh=>
    rw [paEvalComp parity s,Equations.comp]
    rw [ih]
    congr 1
    funext i
    exact jh i xs
  | @recN k b p ib ip =>
    let tail := fun j : Fin k=>xs j.succ
    let recP : PR (k+1) := .recN b p
    have he : xs=push (xs 0) tail := funext (fun j=>Fin.cases rfl (fun _=>rfl) j)
    rw [he]
    let args : Fin (k+1)→E 1 := Fin.cases (ModelExpr.arg 0) (fun j=>ModelExpr.param (tail j))
    let out := ModelExpr.pr recP args
    let all : Fin (k+1+1)→E 1 := Fin.cases out args
    have hd : D (fun ys : Fin 1→M=>eval recP (push (ys 0) tail)=paEval parity s recP (push (ys 0) tail)) := by
      let d := Classical.choice (paEvalGraphDef parity s recP)
      apply (substituteDef parity s d (fun i=>(all i).value) (fun i=>(all i).graph)).congr
      intro ys
      have e : (fun i=>(args i).value ys)=push (ys 0) tail :=
        funext (fun i=>Fin.cases rfl (fun _=>rfl) i)
      change eval recP (fun i=>(args i).value ys)=paEval parity s recP (fun i=>(args i).value ys) ↔ _
      rw [e]
    have hh : ∀ a : M,eval recP (push a tail)=paEval parity s recP (push a tail) := by
      apply definableInduction parity s (fun a=>eval recP (push a tail)=paEval parity s recP (push a tail)) hd
      · change eval (.recN b p) (push Z tail)=paEval parity s (.recN b p) (push Z tail)
        rw [paEvalRecZ parity s,Equations.recZ,ib]
      · intro a ha
        change eval (.recN b p) (push (S a) tail)=paEval parity s (.recN b p) (push (S a) tail)
        rw [paEvalRecS parity s,Equations.recS]
        change eval p (push (eval recP (push a tail)) (push a tail))=paEval parity s p (push (paEval parity s recP (push a tail)) (push a tail))
        rw [ha,ip]
    exact (hh (xs 0)).symm

/-- Exact PA arithmetic definition of every actual model PR graph. -/
theorem actualPRDef {k : Nat} (p : PR k) :
    Def A P Q (k+1) (fun xs=>xs 0=eval p (fun i=>xs i.succ)) := by
  have hd := numericEvalDef H NA NS NR p
  have he : (fun xs : Fin (k+1)→M=>xs 0=paEval parity s p (fun i=>xs i.succ))=
      (fun xs=>xs 0=eval p (fun i=>xs i.succ)) := by
    funext xs
    rw [paEvalEq parity s]
  exact he ▸ hd

#print axioms modelNamesRepeated
#print axioms paEvalEq
#print axioms actualPRDef
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
