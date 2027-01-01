import OrdinalAnalysisAdaptersPASchematic436.SchemaAlphaGraph
import OrdinalAnalysisAdaptersPAClockReflection436.PredicateMacroCompileAt

/-! Canonical normalized interpretation of the actual predicate macro
syntax, independent of the finite source binder allocation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace L2Logic.PredicateMacro
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Schematic.Numeric
open PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls
open L2Logic.L2 L2Logic.ACA0.Context
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]

def Arg.rawTerm {n : Nat} (a : Arg n) (xs : Fin n→M) : M :=
  match a with
  | .var i=>xs i
  | .zero=>pairN (lit 1) Z
  | .succ b=>pairN (lit 2) (b.rawTerm xs)

theorem Arg.rawTermEq {n : Nat} (a : Arg n) (ts : Fin n→NTerm) (E : Nat→M) :
    a.rawTerm (fun i=>termEnv E (ts i))=termEnv E (a.term ts) := by
  induction a with
  | var=>rfl
  | zero=>rfl
  | succ a ih=>rw [Arg.rawTerm,Arg.term,termEnv,ih]

def macroSize (s : M) : {n : Nat}→Macro n→M
  | _,.check p _ => schemaSize Z (graphPattern p)
  | _,.mem _ => s
  | _,.imp p q => S (macroSize s p ⊕ₚ macroSize s q)
  | _,.neg p => S (macroSize s p)
  | _,.all p => S (macroSize s p)

def macroNorm (P : M→M) (s o : M) : {n : Nat}→Macro n→(Fin n→M)→M
  | _,.check p args,xs => schemaNormEnv Z o (graphPattern p)
      (graphArgVals (fun i=>(args i).rawTerm xs) (pairN (lit 2) (pairN (lit 1) Z)))
  | _,.mem a,xs=>P (a.rawTerm xs)
  | _,.imp p q,xs=>pairN (lit 3) (pairN (macroNorm P s o p xs) (macroNorm P s o q xs))
  | _,.neg p,xs=>pairN (lit 4) (macroNorm P s o p xs)
  | _,.all p,xs=>
    let y := o⊕ₚ S (macroSize s p)
    pairN (lit 5) (pairN y (macroNorm P s o p (Fin.cases (pairN Z y) xs)))

theorem macroSizeCompile {n : Nat} (a : M) (r : Macro n) (ts : Fin n→NTerm) :
    schemaSize a (compile r ts)=macroSize (at1 logicalSizePR a) r := by
  induction r with
  | check p args=>exact schemaGraphSize a Z p _ _ _ _
  | mem=>rfl
  | imp p q ih jh=>rw [compile,schemaSize,macroSize,ih,jh]
  | neg p ih=>rw [compile,schemaSize,macroSize,ih]
  | all p ih=>rw [compile,schemaSize,macroSize,ih]

theorem macroSizeCompileAt {n : Nat} (a : M) (r : Macro n) (ts : Fin n→NTerm) (k : Nat) :
    schemaSize a (compileAt r ts k)=macroSize (at1 logicalSizePR a) r := by
  induction r generalizing k with
  | check p args=>exact schemaGraphSize a Z p _ _ _ _
  | mem=>rfl
  | imp p q ih jh=>rw [compileAt,schemaSize,macroSize,ih,jh]
  | neg p ih=>rw [compileAt,schemaSize,macroSize,ih]
  | all p ih=>rw [compileAt,schemaSize,macroSize,ih]

theorem macroNormCompile {n : Nat} (a o : M) (r : Macro n) (ts : Fin n→NTerm) (E : Nat→M) :
    schemaNormEnv a o (compile r ts) E =
    macroNorm (fun t=>at2 formSubPR a (pairN Z t)) (at1 logicalSizePR a) o r (fun i=>termEnv E (ts i)) := by
  induction r generalizing E with
  | check p args=>
    rw [compile,macroNorm]
    have h := schemaGraphPattern a o p (fun i=>(args i).term ts) (.num 1) E
    change schemaNormEnv a o (graph p (fun i=>(args i).term ts) (.num 1)) E=
      schemaNormEnv Z o (graphPattern p) (graphArgVals (fun i=>(args i).rawTerm (fun j=>termEnv E (ts j))) _)
    rw [h]
    apply Eq.trans (schemaNormPAIndep a Z o _ _)
    apply congrArg (schemaNormEnv Z o (graphPattern p))
    congr 1
    funext i
    exact (Arg.rawTermEq (args i) ts E).symm
  | mem t=>rw [compile,schemaNormEnv,macroNorm,Arg.rawTermEq]
  | imp p q ih jh=>rw [compile,schemaNormEnv,macroNorm,ih,jh]
  | neg p ih=>rw [compile,schemaNormEnv,macroNorm,ih]
  | all p ih=>
    rw [compile,schemaNormEnv,macroNorm,macroSizeCompile a p,ih]
    let k := bound ts .zero
    let y := o⊕ₚ S (macroSize (at1 logicalSizePR a) p)
    change pairN (lit 5) (pairN y (macroNorm _ _ o p
      (fun i=>termEnv (envSet E k (pairN Z y)) (Fin.cases (.var k) ts i)))) =
      pairN (lit 5) (pairN y (macroNorm _ _ o p (Fin.cases (pairN Z y) (fun i=>termEnv E (ts i)))))
    apply congrArg (fun w=>pairN (lit 5) (pairN y w))
    apply congrArg (macroNorm _ _ o p)
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [Fin.cases_zero,termEnv,envSet,ite_true]
    · simp only [Fin.cases_succ]
      apply termEnvCongr
      intro j' hj'
      rw [envSet,ite_eq_right (Nat.ne_of_lt (boundArg ts .zero j j' hj'))]

theorem macroNormCompileAt {n : Nat} (a o : M) (r : Macro n) (ts : Fin n→NTerm) (k : Nat) (E : Nat→M)
    (fresh : ∀ i j,j∈(ts i).vars→j<k) :
    schemaNormEnv a o (compileAt r ts k) E =
    macroNorm (fun t=>at2 formSubPR a (pairN Z t)) (at1 logicalSizePR a) o r (fun i=>termEnv E (ts i)) := by
  induction r generalizing k E with
  | check p args=>
    change schemaNormEnv a o (compile (.check p args) ts) E=_
    exact macroNormCompile _ _ _ _ _
  | mem t=>rw [compileAt,schemaNormEnv,macroNorm,Arg.rawTermEq]
  | imp p q ih jh=>rw [compileAt,schemaNormEnv,macroNorm,ih ts k E fresh,jh ts k E fresh]
  | neg p ih=>rw [compileAt,schemaNormEnv,macroNorm,ih ts k E fresh]
  | all p ih=>
    have f (i : Fin (_+1)) (j : Nat) (hj : j∈(Fin.cases (motive:=fun _=>NTerm) (.var k) ts i).vars) : j<k+1 := by
      revert hj
      refine Fin.cases ?_ (fun l=>?_) i
      · simp [PALogic.Spec.PA.Term.vars];intro hj;subst j;exact Nat.lt_succ_self _
      · exact fun h=>Nat.lt_succ_of_lt (fresh _ _ h)
    rw [compileAt,schemaNormEnv,macroNorm,macroSizeCompileAt a p,ih _ _ _ f]
    let y := o⊕ₚ S (macroSize (at1 logicalSizePR a) p)
    change pairN (lit 5) (pairN y (macroNorm _ _ o p
      (fun i=>termEnv (envSet E k (pairN Z y)) (Fin.cases (.var k) ts i)))) =
      pairN (lit 5) (pairN y (macroNorm _ _ o p (Fin.cases (pairN Z y) (fun i=>termEnv E (ts i)))))
    apply congrArg (fun w=>pairN (lit 5) (pairN y w))
    apply congrArg (macroNorm _ _ o p)
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [Fin.cases_zero,termEnv,envSet,ite_true]
    · simp only [Fin.cases_succ]
      apply termEnvCongr
      intro j' hj'
      rw [envSet,ite_eq_right (Nat.ne_of_lt (fresh j j' hj'))]

#print axioms macroNormCompile
#print axioms macroNormCompileAt
end L2Logic.PredicateMacro
