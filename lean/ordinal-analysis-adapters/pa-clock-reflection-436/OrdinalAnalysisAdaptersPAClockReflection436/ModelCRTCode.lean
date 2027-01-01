import OrdinalAnalysisAdaptersPAClockReflection436.ModelBetaProduct
import OrdinalAnalysisAdaptersPAClockReflection436.ModelCRTPromote
/-! Literal PR CRT fold with a fixed PR row and all its parameters.
The output at stage i has fitted exactly the first i residues. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Aperture.PRA.Packed
open Aperture.PRA Aperture.Bridge Aperture.Code
open L2Logic.CodedOmega.Literal
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

/-- Step coordinates: previous solution, next row index, common
multiple c, then the unchanged original row parameters. -/
def crtValue {n : Nat} (p : PR (n+1)) : PR (n+3) :=
  .comp p (Fin.cases (.proj 1) (fun j=>.proj j.succ.succ.succ))
def crtProd {n : Nat} : PR (n+3) := two (prodCode betaModCode) (.proj 1) (.proj 2)
def crtInv {n : Nat} : PR (n+3) :=
  .comp (prodCode pairInverseCode) (Fin.cases (.proj 1) (Fin.cases (.proj 1) (fun _=>.proj 2)))
def crtStep {n : Nat} (p : PR (n+1)) : PR (n+3) :=
  add (.proj 0) (two timesPR (two timesPR crtProd crtInv)
    (add (crtValue p) (two timesPR (two timesPR (inc (.proj 1)) (.proj 2)) (.proj 0))))

def crtCode {n : Nat} (p : PR (n+1)) : PR (n+2) := .recN .zero (crtStep p)

def crtM {n : Nat} (p : PR (n+1)) (i c : M) (xs : Fin n→M) :=
  eval (crtCode p) (push i (push c xs))

theorem crtZero {n : Nat} (p : PR (n+1)) (c : M) (xs : Fin n→M) :
    crtM p Z c xs=Z := by
  unfold crtM crtCode
  rw [Equations.recZ,Equations.zero]

theorem crtValueExact {n : Nat} (p:PR (n+1)) (b i c : M) (xs : Fin n→M) :
    eval (crtValue p) (push b (push i (push c xs)))=eval p (push i xs) := by
  unfold crtValue
  rw [Equations.comp]
  congr
  funext j
  refine Fin.cases ?_ (fun k=>?_) j <;> simp only [Fin.cases_zero,Fin.cases_succ,Equations.proj] <;> rfl

theorem crtProdExact {n : Nat} (b i c : M) (xs : Fin n→M) :
    eval crtProd (push b (push i (push c xs)))=prodModM i c := by
  unfold crtProd
  rw [twoE,Equations.proj,Equations.proj]
  rfl

theorem crtInvExact {n : Nat} (b i c : M) (xs : Fin n→M) :
    eval crtInv (push b (push i (push c xs)))=prodInverseM i i c := by
  unfold crtInv
  rw [Equations.comp]
  change eval (prodCode pairInverseCode) _=eval (prodCode pairInverseCode)
    (push i (push i (push c Fin.elim0)))
  congr
  funext j
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) j) j
  all_goals (simp only [Fin.cases_zero,Fin.cases_succ,Equations.proj]; rfl)

theorem crtStepExact {n : Nat} (p:PR (n+1)) (b i c : M) (xs : Fin n→M) :
    eval (crtStep p) (push b (push i (push c xs)))=
      promoteM b (prodModM i c) (prodInverseM i i c) (eval p (push i xs))
        (timesM (S i) c) := by
  unfold crtStep
  rw [addE,Equations.proj,twoE,twoE,crtProdExact,crtInvExact,addE,crtValueExact,
    twoE,twoE,incE,Equations.proj,Equations.proj,Equations.proj]
  rfl

theorem crtSucc {n : Nat} (p : PR (n+1)) (i c : M) (xs : Fin n→M) :
    crtM p (S i) c xs=
      promoteM (crtM p i c xs) (prodModM i c) (prodInverseM i i c)
        (eval p (push i xs)) (timesM (S i) c) := by
  unfold crtM crtCode
  rw [Equations.recS,crtStepExact]

theorem termCRT {n : Nat} (p:PR (n+1)) (c:M) (xs:Fin n→M) :
    Term (fun i=>crtM p i c xs) := termVector (crtCode p) (push c xs)

theorem crtRows {n : Nat} (p:PR (n+1)) (xs:Fin n→M) (N c : M)
    (common : ∀ d,d≠Z → d≤ₚN → remM c d=Z) :
    ∀ i j, i≤ₚS N → j<ₚi →
      ModEq (indexMod (S j) c) (crtM p i c xs) (eval p (push j xs)) := by
  intro i j iN ji
  let m:=indexMod (S j) c
  have nz:m≠Z:=indexModNZ _ _
  have inv : ∀ k:M,k≤ₚS N → j<ₚk → ModEq m (crtM p k c xs) (eval p (push j xs)) := by
    refine Model.induction (fun k=>k≤ₚS N → j<ₚk → ModEq m (crtM p k c xs) (eval p (push j xs))) ?_ ?_ ?_
    · apply QF.imp
      · unfold LEq; pra_matrix
      · apply QF.imp
        · unfold LTh LEq; pra_matrix
        · unfold ModEq remM
          apply QF.eq
          · apply Term.bin
            · exact termCRT p c xs
            · exact Term.par m
          · exact Term.par (remM (eval p (push j xs)) m)
    · intro _ no; exact False.elim (noSuccZ _ no)
    · intro k ih kn jk
      rw [crtSucc]
      rcases ltOrEq (lePred jk) with lt|eq
      · have old:=ih (leTrans (leStep _) kn) lt
        have preserve:=promoteOld (crtM p k c xs) (prodModM k c) (prodInverseM k k c)
          (eval p (push k xs)) (timesM (S k) c) m nz (prodModDivisible j k c lt)
        exact Eq.trans preserve old
      · subst k
        have invP := productInverse j c (fun d dn dj=>common d dn (leTrans dj (lePred kn)))
        rw [indexModSucc] at invP
        rw [show m=S (timesM (S j) c) from indexModSucc _ _]
        exact promoteNew _ _ _ _ _ invP
  exact inv i iN ji

#print axioms crtRows
end Aperture.PRA.Packed
