import OrdinalAnalysisAdaptersPAModel436.PASyntaxHeightModel

/-! Actual primitive-recursive canonical PA syntax constructors and their
model-validity rules. Dynamic formula parameters remain numeric, and all
rules apply in arbitrary first-order PRA models. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M] {k : Nat}
attribute [local irreducible] formHeightPR termHeightPR

def VTerm (t : M) : Prop := at1 termValidPR t=S Z
def VForm (f : M) : Prop := at1 formValidPR f=S Z

theorem vTermIff (t : M) : VTerm t ↔ F t=at1 termHeightPR (G t) ∧ at1 termHeightPR (G t)≠Z := by
  unfold VTerm termValidPR at1
  simp only [chooseE,oneE,Equations.proj,fE,gE,eqIfE',constE,Equations.zero]
  change cond (at1 termHeightPR (G t)) Z (if F t=at1 termHeightPR (G t) then S Z else Z) = S Z ↔ F t=at1 termHeightPR (G t) ∧ at1 termHeightPR (G t)≠Z
  by_cases h : at1 termHeightPR (G t)=Z
  · rw [h,condZ];simp [Ne.symm (Equations.nz (Z:M))]
  · rw [condNZ h]
    split <;> simp_all [Ne.symm (Equations.nz (Z:M))]

theorem vFormIff (f : M) : VForm f ↔ F f=at1 formHeightPR (G f) ∧ at1 formHeightPR (G f)≠Z := by
  unfold VForm formValidPR at1
  simp only [chooseE,oneE,Equations.proj,fE,gE,eqIfE',constE,Equations.zero]
  change cond (at1 formHeightPR (G f)) Z (if F f=at1 formHeightPR (G f) then S Z else Z) = S Z ↔ F f=at1 formHeightPR (G f) ∧ at1 formHeightPR (G f)≠Z
  by_cases h : at1 formHeightPR (G f)=Z
  · rw [h,condZ];simp [Ne.symm (Equations.nz (Z:M))]
  · rw [condNZ h]
    split <;> simp_all [Ne.symm (Equations.nz (Z:M))]

def canonT (t : PR k) := Aperture.Code.pair (one termHeightPR t) t
def canonF (f : PR k) := Aperture.Code.pair (one formHeightPR f) f
abbrev canonTN (t : M) := pairN (at1 termHeightPR t) t
abbrev canonFN (f : M) := pairN (at1 formHeightPR f) f

@[pra_eval] theorem canonTE (t : PR k) (v : Fin k→M) : Aperture.PRA.eval (canonT t) v=canonTN (Aperture.PRA.eval t v) := by rw [canonT,pairE,oneE]
@[pra_eval] theorem canonFE (f : PR k) (v : Fin k→M) : Aperture.PRA.eval (canonF f) v=canonFN (Aperture.PRA.eval f v) := by rw [canonF,pairE,oneE]

theorem canonTValid (t : M) : VTerm (canonTN t) ↔ at1 termHeightPR t≠Z := by rw [vTermIff,fstPair,sndPair];simp

theorem canonFValid (f : M) : VForm (canonFN f) ↔ at1 formHeightPR f≠Z := by rw [vFormIff,fstPair,sndPair];simp

def mkVar (x : PR k) := canonT (var x)
def mkZero : PR k := canonT zero
def mkSucc (t : PR k) := canonT (succ (raw t))
def mkAdd (t u : PR k) := canonT (bin 3 (raw t) (raw u))
def mkMul (t u : PR k) := canonT (bin 4 (raw t) (raw u))
def mkEq (t u : PR k) := canonF (eq (raw t) (raw u))
def mkLt (t u : PR k) := canonF (lt (raw t) (raw u))
def mkImp (p q : PR k) := canonF (imp (raw p) (raw q))
def mkNeg (p : PR k) := canonF (neg (raw p))
def mkAll (x p : PR k) := canonF (all x (raw p))
def mkEx (x p : PR k) := mkNeg (mkAll x (mkNeg p))

private theorem unaryPositive {a : M} (ha : a≠Z) : uHM a≠Z := by rw [uHM,ite_eq_right ha];exact Equations.nz _
private theorem binaryPositive {a b : M} (ha : a≠Z) (hb : b≠Z) : bHM a b≠Z := by rw [bHM,ite_eq_right ha,ite_eq_right hb];exact Equations.nz _

attribute [local simp] canonTE canonFE binModel taggedModel rawModel formOKModel termOKModel Equations.zero

theorem validVar (x : PR k) (v : Fin k→M) : VTerm (Aperture.PRA.eval (mkVar x) v) := by
  simp only [mkVar,canonTE,var,taggedModel,canonTValid]
  change at1 termHeightPR (pairN Z (Aperture.PRA.eval x v))≠Z
  rw [termVar];exact Equations.nz _
theorem validZero (v : Fin k→M) : VTerm (Aperture.PRA.eval mkZero v) := by
  simp only [mkZero,canonTE,zero,taggedModel,Equations.zero,canonTValid]
  change at1 termHeightPR (pairN (S Z) Z)≠Z
  rw [termZero];exact Equations.nz _
theorem validSucc (t : PR k) (v : Fin k→M) (ht : VTerm (Aperture.PRA.eval t v)) : VTerm (Aperture.PRA.eval (mkSucc t) v) := by
  simp only [mkSucc,canonTE,succ,taggedModel,rawModel,canonTValid]
  rw [termSucc];exact unaryPositive ((vTermIff _).mp ht).2
theorem validAdd (t u : PR k) (v : Fin k→M) (ht : VTerm (Aperture.PRA.eval t v)) (hu : VTerm (Aperture.PRA.eval u v)) : VTerm (Aperture.PRA.eval (mkAdd t u) v) := by
  simp only [mkAdd,canonTE,binModel,rawModel,canonTValid]
  rw [termBinary _ _ 3 (Or.inl rfl)];exact binaryPositive ((vTermIff _).mp ht).2 ((vTermIff _).mp hu).2
theorem validMul (t u : PR k) (v : Fin k→M) (ht : VTerm (Aperture.PRA.eval t v)) (hu : VTerm (Aperture.PRA.eval u v)) : VTerm (Aperture.PRA.eval (mkMul t u) v) := by
  simp only [mkMul,canonTE,binModel,rawModel,canonTValid]
  rw [termBinary _ _ 4 (Or.inr rfl)];exact binaryPositive ((vTermIff _).mp ht).2 ((vTermIff _).mp hu).2
theorem validEq (t u : PR k) (v : Fin k→M) (ht : VTerm (Aperture.PRA.eval t v)) (hu : VTerm (Aperture.PRA.eval u v)) : VForm (Aperture.PRA.eval (mkEq t u) v) := by
  simp only [mkEq,canonFE,eq,binModel,rawModel,canonFValid]
  rw [formAtom _ _ 0 (Or.inl rfl)];exact binaryPositive ((vTermIff _).mp ht).2 ((vTermIff _).mp hu).2
theorem validLt (t u : PR k) (v : Fin k→M) (ht : VTerm (Aperture.PRA.eval t v)) (hu : VTerm (Aperture.PRA.eval u v)) : VForm (Aperture.PRA.eval (mkLt t u) v) := by
  simp only [mkLt,canonFE,lt,binModel,rawModel,canonFValid]
  rw [formAtom _ _ 1 (Or.inr rfl)];exact binaryPositive ((vTermIff _).mp ht).2 ((vTermIff _).mp hu).2
theorem validImp (p q : PR k) (v : Fin k→M) (hp : VForm (Aperture.PRA.eval p v)) (hq : VForm (Aperture.PRA.eval q v)) : VForm (Aperture.PRA.eval (mkImp p q) v) := by
  simp only [mkImp,canonFE,imp,binModel,rawModel,canonFValid]
  rw [formImp];exact binaryPositive ((vFormIff _).mp hp).2 ((vFormIff _).mp hq).2
theorem validNeg (p : PR k) (v : Fin k→M) (hp : VForm (Aperture.PRA.eval p v)) : VForm (Aperture.PRA.eval (mkNeg p) v) := by
  simp only [mkNeg,canonFE,neg,taggedModel,rawModel,canonFValid]
  rw [formNeg];exact unaryPositive ((vFormIff _).mp hp).2
theorem validAll (x p : PR k) (v : Fin k→M) (hp : VForm (Aperture.PRA.eval p v)) : VForm (Aperture.PRA.eval (mkAll x p) v) := by
  simp only [mkAll,canonFE,all,binModel,rawModel,canonFValid]
  rw [formAll];exact unaryPositive ((vFormIff _).mp hp).2
theorem validEx (x p : PR k) (v : Fin k→M) (hp : VForm (Aperture.PRA.eval p v)) : VForm (Aperture.PRA.eval (mkEx x p) v) := validNeg _ _ (validAll _ _ _ (validNeg _ _ hp))

#print axioms validEx
#print axioms validMul
end PALogic.Spec.PA.NumericSyntax.Model
