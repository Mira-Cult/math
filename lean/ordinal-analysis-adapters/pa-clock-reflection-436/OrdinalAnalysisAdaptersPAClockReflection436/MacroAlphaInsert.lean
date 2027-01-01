import OrdinalAnalysisAdaptersPAClockReflection436.MacroAlphaEnv

/-! Literal macro normalization commutes with argument substitution
and with independently generated predicate macro insertion. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace L2Logic.PredicateMacro
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Schematic.Numeric
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

theorem Arg.rawSub {n m : Nat} (a : Arg n) (f : Fin n→Arg m) (xs : Fin m→M) :
    (a.sub f).rawTerm xs=a.rawTerm (fun i=>(f i).rawTerm xs) := by
  induction a with
  | var=>rfl
  | zero=>rfl
  | succ a ih=>rw [Arg.sub,Arg.rawTerm,Arg.rawTerm,ih]
theorem Arg.rawUp {n : Nat} (a : Arg n) (x : M) (xs : Fin n→M) :
    a.up.rawTerm (Fin.cases x xs)=a.rawTerm xs := by rw [Arg.up,Arg.rawSub];rfl
theorem rawLift {n m : Nat} (f : Fin n→Arg m) (x : M) (xs : Fin m→M) :
    (fun i=>(liftArgs f i).rawTerm (Fin.cases x xs))=Fin.cases x (fun i=>(f i).rawTerm xs) := by
  funext i
  refine Fin.cases rfl (fun j=>?_) i
  change (f j).up.rawTerm (Fin.cases x xs)=(f j).rawTerm xs
  exact Arg.rawUp _ _ _

theorem macroSizeSub {n m : Nat} (s : M) (r : Macro n) (f : Fin n→Arg m) :
    macroSize s (subst r f)=macroSize s r := by
  induction r generalizing m with
  | check=>rfl
  | mem=>rfl
  | imp p q ih jh=>rw [subst,macroSize,macroSize,ih,jh]
  | neg p ih=>rw [subst,macroSize,macroSize,ih]
  | all p ih=>rw [subst,macroSize,macroSize,ih]

theorem macroNormSubst {n m : Nat} (P : M→M) (s o : M) (r : Macro n) (f : Fin n→Arg m) (xs : Fin m→M) :
    macroNorm P s o (subst r f) xs=macroNorm P s o r (fun i=>(f i).rawTerm xs) := by
  induction r generalizing m with
  | check p args=>simp only [subst,macroNorm,Arg.rawSub]
  | mem a=>rw [subst,macroNorm,macroNorm,Arg.rawSub]
  | imp p q ih jh=>rw [subst,macroNorm,macroNorm,ih,jh]
  | neg p ih=>rw [subst,macroNorm,macroNorm,ih]
  | all p ih=>rw [subst,macroNorm,macroNorm,macroSizeSub,ih,rawLift]

theorem macroSizeInsert {n p : Nat} (s : M) (r : Macro n) (Q : Macro (p+1)) (params : Fin p→Arg n) :
    macroSize s (insert Q r params)=macroSize (macroSize s Q) r := by
  induction r with
  | check=>rfl
  | mem=>exact macroSizeSub _ _ _
  | imp r t ih jh=>rw [insert,macroSize,macroSize,ih,jh]
  | neg r ih=>rw [insert,macroSize,macroSize,ih]
  | all r ih=>rw [insert,macroSize,macroSize,ih]

theorem macroNormInsert {n p : Nat} (P : M→M) (s o : M) (r : Macro n) (Q : Macro (p+1))
    (params : Fin p→Arg n) (xs : Fin n→M) :
    macroNorm P s o (insert Q r params) xs=
      macroNorm (fun a=>macroNorm P s o Q (Fin.cases a (fun i=>(params i).rawTerm xs))) (macroSize s Q) o r xs := by
  induction r with
  | check=>rfl
  | mem a=>
    rw [insert,macroNormSubst,macroNorm]
    have eq : (fun i:Fin (p+1)=>(Fin.cases (motive:=fun _=>Arg _) a params i).rawTerm xs)=
        Fin.cases (a.rawTerm xs) (fun i=>(params i).rawTerm xs) := by
      funext i;exact Fin.cases rfl (fun _=>rfl) i
    rw [eq]
  | imp r t ih jh=>rw [insert,macroNorm,macroNorm,ih,jh]
  | neg r ih=>rw [insert,macroNorm,macroNorm,ih]
  | all r ih=>
    rw [insert,macroNorm,macroNorm,macroSizeInsert,ih]
    let y := o⊕ₚ S (macroSize (macroSize s Q) r)
    change pairN (lit 5) (pairN y (macroNorm (fun a=>macroNorm P s o Q
      (Fin.cases a (fun i=>(params i).up.rawTerm (Fin.cases (pairN Z y) xs)))) (macroSize s Q) o r (Fin.cases (pairN Z y) xs))) =
      pairN (lit 5) (pairN y (macroNorm (fun a=>macroNorm P s o Q
      (Fin.cases a (fun i=>(params i).rawTerm xs))) (macroSize s Q) o r (Fin.cases (pairN Z y) xs)))
    simp only [Arg.rawUp]

#print axioms macroNormSubst
#print axioms macroNormInsert
end L2Logic.PredicateMacro
