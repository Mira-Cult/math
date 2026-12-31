import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCollapseNumericRows
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinBoundedPR
set_option autoImplicit false
namespace FiniteOrderAnalysis.HenkinCollapseNumericRules
open Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (three four)
open FiniteOrderAnalysis.HenkinCollapseNumericRows

def yes (k : Nat) : PR k := inc .zero
def andF {k} (a b : PR k) := eqIf a (yes k) b .zero
def orF {k} (a b : PR k) := eqIf a (yes k) (yes k) b
def notF {k} (a : PR k) := eqIf a (yes k) .zero (yes k)

def livePR : PR 2 := three lookupPR (.proj 0) (.proj 1) (.proj 1)
def beforePR : PR 3 := eqIf (.proj 1) (.proj 2) .zero lookupPR

/-- Padded finite base is numeric on the complement and puts the
complement below all admitted labels. -/
def basePR : PR 3 :=
  let p : PR 3 := .proj 0
  let a : PR 3 := .proj 1
  let b : PR 3 := .proj 2
  eqIf (two livePR p a) (yes 3)
    (eqIf (two livePR p b) (yes 3) beforePR .zero)
    (eqIf (two livePR p b) (yes 3) (yes 3) (ltIf a b (yes 3) .zero))

def admitCheck (support : PR 2) : PR 3 :=
  let q : PR 3 := .proj 0
  let p : PR 3 := .proj 1
  let t : PR 3 := .proj 2
  eqIf (two support q t) (yes 3) (two livePR p q) (yes 3)

def admitPR (support valid : PR 2) : PR 2 :=
  andF valid (three (FiniteOrderAnalysis.HenkinBoundedPR.allBeforePR (admitCheck support))
    (.proj 1) (.proj 0) (.proj 1))

def upperCheck (support : PR 2) : PR 4 :=
  let q : PR 4 := .proj 0
  let p : PR 4 := .proj 1
  let n : PR 4 := .proj 2
  let b : PR 4 := .proj 3
  eqIf (two support q n) (yes 4) (three beforePR p q b) (yes 4)

def upperPR (support : PR 2) (arg : PR 3) : PR 3 :=
  let p : PR 3 := .proj 0
  let n : PR 3 := .proj 1
  let b : PR 3 := .proj 2
  andF (two livePR p b)
    (andF arg (four (FiniteOrderAnalysis.HenkinBoundedPR.allBeforePR (upperCheck support)) n p n b))

def cutCheck (support : PR 2) (arg : PR 3) : PR 4 :=
  let b : PR 4 := .proj 0
  let p : PR 4 := .proj 1
  let n : PR 4 := .proj 2
  let a : PR 4 := .proj 3
  notF (andF (three (upperPR support arg) p n b)
    (orF (eqIf b a (yes 4) .zero) (three beforePR p b a)))

def cutPR (support : PR 2) (arg : PR 3) : PR 3 :=
  let p : PR 3 := .proj 0
  let n : PR 3 := .proj 1
  let a : PR 3 := .proj 2
  notF (four (FiniteOrderAnalysis.HenkinBoundedPR.allBeforePR (cutCheck support arg)) n p n a)

def rulePR (support valid : PR 2) (arg : PR 3) : PR 3 :=
  let p : PR 3 := .proj 0
  let a : PR 3 := .proj 1
  let b : PR 3 := .proj 2
  let n := one first p
  let isA := eqIf a n (yes 3) .zero
  let isB := eqIf b n (yes 3) .zero
  let oldA := two livePR p a
  let oldB := two livePR p b
  let cutA := three (cutPR support arg) p n a
  let cutB := three (cutPR support arg) p n b
  orF (andF oldA (andF oldB lookupPR))
    (andF (two (admitPR support valid) p n)
      (orF (andF isA isB)
        (orF (andF isA (andF oldB cutB))
          (andF oldA (andF isB (notF cutA))))))

namespace Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.FullNumeric.ModelSyntax
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

theorem yesEval {k} (v : Fin k→M) : eval (yes k) v=O := by
  unfold yes
  rw [incE,Equations.zero]
  rfl

theorem andEval {k} (a b : PR k) (v : Fin k→M) :
    eval (andF a b) v=if eval a v=O then eval b v else Z := by
  unfold andF
  rw [eqIfE',yesEval,Equations.zero]

theorem orEval {k} (a b : PR k) (v : Fin k→M) :
    eval (orF a b) v=if eval a v=O then O else eval b v := by
  unfold orF
  rw [eqIfE',yesEval]

theorem notEval {k} (a : PR k) (v : Fin k→M) :
    eval (notF a) v=if eval a v=O then Z else O := by
  unfold notF
  rw [eqIfE',yesEval,Equations.zero]

theorem liveEval (p a : M) : at2 livePR p a=at3 lookupPR p a a := by
  unfold livePR at2
  rw [threeE]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl]

theorem beforeEval (p a b : M) : at3 beforePR p a b=
    if a=b then Z else at3 lookupPR p a b := by
  unfold beforePR at3
  simp only [eqIfE',Equations.zero,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]

theorem baseEval (p a b : M) : at3 basePR p a b =
    if at2 livePR p a=O then (if at2 livePR p b=O then at3 beforePR p a b else Z)
    else (if at2 livePR p b=O then O else if a<ₚb then O else Z) := by
  unfold basePR at3
  simp only [eqIfE',yesEval,twoE,ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM,
    Equations.zero,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]


theorem zeroNotOne : (Z:M)≠O := (Equations.nz Z).symm

theorem andOne {k} (a b : PR k) (v : Fin k→M) :
    eval (andF a b) v=O↔eval a v=O∧eval b v=O := by
  rw [andEval]
  by_cases h:eval a v=O <;> simp [h,zeroNotOne]
theorem orOne {k} (a b : PR k) (v : Fin k→M) :
    eval (orF a b) v=O↔eval a v=O∨eval b v=O := by
  rw [orEval]
  by_cases h:eval a v=O <;> simp [h]
theorem notOne {k} (a : PR k) (v : Fin k→M) :
    eval (notF a) v=O↔eval a v≠O := by
  rw [notEval]
  by_cases h:eval a v=O <;> simp [h,zeroNotOne]
theorem eqOne {k} (a b : PR k) (v : Fin k→M) :
    eval (eqIf a b (yes k) .zero) v=O↔eval a v=eval b v := by
  rw [eqIfE',yesEval,Equations.zero]
  by_cases h:eval a v=eval b v <;> simp [h,zeroNotOne]

theorem admitEval (support valid : PR 2) (p t : M) :
    at2 (admitPR support valid) p t=O↔at2 valid p t=O∧
      at3 (FiniteOrderAnalysis.HenkinBoundedPR.allBeforePR (admitCheck support)) t p t=O := by
  unfold admitPR at2
  rw [andOne,threeE]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl]

theorem admitCheckEval (support : PR 2) (q p t : M) :
    at3 (admitCheck support) q p t=
      if at2 support q t=O then at2 livePR p q else O := by
  unfold admitCheck at3
  simp only [eqIfE',yesEval,twoE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]

theorem upperEval (support : PR 2) (arg : PR 3) (p n b : M) :
    at3 (upperPR support arg) p n b=O↔at2 livePR p b=O∧at3 arg p n b=O∧
      at4 (FiniteOrderAnalysis.HenkinBoundedPR.allBeforePR (upperCheck support)) n p n b=O := by
  unfold upperPR at3
  rw [andOne,andOne,twoE,fourE]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]

theorem upperCheckEval (support : PR 2) (q p n b : M) :
    at4 (upperCheck support) q p n b=
      if at2 support q n=O then at3 beforePR p q b else O := by
  unfold upperCheck at4
  simp only [eqIfE',yesEval,twoE,threeE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 4)=Fin.succ 0 by rfl,show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
    show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl]

theorem cutEval (support : PR 2) (arg : PR 3) (p n a : M) :
    at3 (cutPR support arg) p n a=O↔
      at4 (FiniteOrderAnalysis.HenkinBoundedPR.allBeforePR (cutCheck support arg)) n p n a≠O := by
  unfold cutPR at3
  rw [notOne,fourE]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]

theorem cutCheckEval (support : PR 2) (arg : PR 3) (b p n a : M) :
    at4 (cutCheck support arg) b p n a=O↔
      ¬(at3 (upperPR support arg) p n b=O∧(b=a∨at3 beforePR p b a=O)) := by
  unfold cutCheck at4
  rw [notOne]
  simp only [ne_eq,andOne,orOne,eqOne,threeE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 4)=Fin.succ 0 by rfl,
    show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl]

theorem ruleEval (support valid : PR 2) (arg : PR 3) (p a b : M) :
    at3 (rulePR support valid arg) p a b=O↔
      (at2 livePR p a=O∧at2 livePR p b=O∧at3 lookupPR p a b=O)∨
      (at2 (admitPR support valid) p (Packed.F p)=O∧
        ((a=Packed.F p∧b=Packed.F p)∨
         (a=Packed.F p∧at2 livePR p b=O∧at3 (cutPR support arg) p (Packed.F p) b=O)∨
         (at2 livePR p a=O∧b=Packed.F p∧at3 (cutPR support arg) p (Packed.F p) a≠O))) := by
  unfold rulePR at3
  simp only [orOne,andOne,notOne,eqOne,twoE,threeE,oneE,fE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]
  rfl

#print axioms ruleEval
#print axioms baseEval
end Model
end FiniteOrderAnalysis.HenkinCollapseNumericRules

