import OrdinalAnalysisAdaptersPAClockReflection436.ModelBetaInverse
/-! Fixed PR finite products and sums of actual PR rows, with
arbitrary-model equations and divisibility/size invariants. The
induction formulas have genuine QF witnesses. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Aperture.PRA.Packed
open Aperture.PRA Aperture.Bridge Aperture.Code
open L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

def rowShift {n : Nat} (p : PR (n+1)) : PR (n+2) :=
  .comp p (fun j=>.proj j.succ)

theorem rowShiftExact {n : Nat} (p : PR (n+1)) (a i : M) (xs : Fin n→M) :
    eval (rowShift p) (push a (push i xs))=eval p (push i xs) := by
  unfold rowShift
  rw [Equations.comp]
  congr
  funext j
  rw [Equations.proj]
  rfl

def prodCode {n : Nat} (p : PR (n+1)) : PR (n+1) :=
  .recN (constant 1) (two timesPR (.proj 0) (rowShift p))

def sumCode {n : Nat} (p : PR (n+1)) : PR (n+1) :=
  .recN .zero (add (.proj 0) (rowShift p))

def prodM {n : Nat} (p : PR (n+1)) (k : M) (xs : Fin n→M) :=
  eval (prodCode p) (push k xs)
def sumM {n : Nat} (p : PR (n+1)) (k : M) (xs : Fin n→M) :=
  eval (sumCode p) (push k xs)

theorem prodZero {n : Nat} (p : PR (n+1)) (xs : Fin n→M) :
    prodM p Z xs=O := by
  unfold prodM prodCode
  rw [Equations.recZ,constE]
  rfl

theorem prodSucc {n : Nat} (p : PR (n+1)) (k : M) (xs : Fin n→M) :
    prodM p (S k) xs=timesM (prodM p k xs) (eval p (push k xs)) := by
  unfold prodM prodCode
  rw [Equations.recS,twoE,Equations.proj,rowShiftExact]
  rfl

theorem sumZero {n : Nat} (p : PR (n+1)) (xs : Fin n→M) :
    sumM p Z xs=Z := by
  unfold sumM sumCode
  rw [Equations.recZ,Equations.zero]

theorem sumSucc {n : Nat} (p : PR (n+1)) (k : M) (xs : Fin n→M) :
    sumM p (S k) xs=sumM p k xs⊕ₚeval p (push k xs) := by
  unfold sumM sumCode
  rw [Equations.recS,addE,Equations.proj,rowShiftExact]
  rfl

theorem termVector {n : Nat} (p : PR (n+1)) (xs : Fin n→M) :
    Term (fun k=>eval p (push k xs)) := by
  apply Term.call
  intro i
  exact Fin.cases Term.arg (fun j=>Term.par (xs j)) i

theorem termProd {n : Nat} (p : PR (n+1)) (xs : Fin n→M) :
    Term (fun k=>prodM p k xs) := termVector (prodCode p) xs

theorem termSum {n : Nat} (p : PR (n+1)) (xs : Fin n→M) :
    Term (fun k=>sumM p k xs) := termVector (sumCode p) xs

theorem multipleMulRight {a m : M} (nz:m≠Z) (h:remM a m=Z) (c : M) :
    remM (timesM a c) m=Z := by
  have e:=quotientDivides _ _ h
  rw [←e]
  have eq : timesM (timesM (quotM a m) m) c=timesM (timesM (quotM a m) c) m := by
    rw [mulMAssoc,mulMComm m c,←mulMAssoc]
  -- Rewriting the dividend must not unfold the quotient's argument.
  rw [show timesM (timesM (quotM a m) m) c=timesM (timesM (quotM a m) c) m from eq]
  exact remMulZero _ _ nz

theorem multipleMulLeft {a m : M} (nz:m≠Z) (h:remM a m=Z) (c : M) :
    remM (timesM c a) m=Z := by
  rw [mulMComm c a]
  exact multipleMulRight nz h c

theorem prodMultiple {n : Nat} (p : PR (n+1)) (xs : Fin n→M)
    (i j m : M) (nz:m≠Z) (jlt:j<ₚi) (h:remM (eval p (push j xs)) m=Z) :
    remM (prodM p i xs) m=Z := by
  have inv : ∀ k:M,j<ₚk → remM (prodM p k xs) m=Z := by
    refine Model.induction (fun k=>j<ₚk → remM (prodM p k xs) m=Z) ?_ ?_ ?_
    · apply QF.imp
      · unfold LTh LEq; pra_matrix
      · unfold remM
        apply QF.eq
        · apply Term.bin
          · exact termProd p xs
          · exact Term.par m
        · exact Term.par Z
    · intro bad; exact False.elim (noSuccZ _ bad)
    · intro k ih jk
      rw [prodSucc]
      rcases ltOrEq (lePred jk) with lt|eq
      · exact multipleMulRight nz (ih lt) _
      · subst k
        exact multipleMulLeft nz h _
  exact inv i jlt

theorem prodPositive {n : Nat} (p : PR (n+1)) (xs : Fin n→M) (i : M)
    (h : ∀ j,j<ₚi→eval p (push j xs)≠Z) : prodM p i xs≠Z := by
  have inv : ∀ k:M,k≤ₚi → prodM p k xs≠Z := by
    refine Model.induction (fun k=>k≤ₚi → prodM p k xs≠Z) ?_ ?_ ?_
    · apply QF.imp
      · unfold LEq; pra_matrix
      · exact QF.ne (termProd p xs) (Term.par Z)
    · intro _; rw [prodZero]; exact Equations.nz _
    · intro k ih ki
      rw [prodSucc]
      exact mulMPositive _ _ (ih (leTrans (leStep _) ki)) (h k ki)
  exact inv i (leR _)

theorem sumContains {n : Nat} (p : PR (n+1)) (xs : Fin n→M) (i j : M)
    (jlt : j<ₚi) : eval p (push j xs)≤ₚsumM p i xs := by
  have inv : ∀ k:M,j<ₚk → eval p (push j xs)≤ₚsumM p k xs := by
    refine Model.induction (fun k=>j<ₚk → eval p (push j xs)≤ₚsumM p k xs) ?_ ?_ ?_
    · apply QF.imp
      · unfold LTh LEq; pra_matrix
      · unfold LEq
        apply QF.eq
        · apply Term.bin
          · exact termSum p xs
          · exact Term.par (eval p (push j xs))
        · exact Term.par Z
    · intro bad; exact False.elim (noSuccZ _ bad)
    · intro k ih jk
      rw [sumSucc]
      rcases ltOrEq (lePred jk) with lt|eq
      · exact leTrans (ih lt) (leParts _ _)
      · subst k
        rw [addComm]
        exact leParts _ _
  exact inv i jlt

/-- Positive factorial and all its literal divisor rows. -/
def factorialCode : PR 1 := prodCode (inc (.proj 0) : PR 1)
def factorialM (i : M) := at1 factorialCode i

theorem factorialEq (i : M) : factorialM i=prodM (inc (.proj 0) : PR 1) i Fin.elim0 := rfl

theorem factorialPositive (i : M) : factorialM i≠Z := by
  rw [factorialEq]
  apply prodPositive
  intro j _
  rw [incE,Equations.proj]
  exact Equations.nz _

theorem factorialMultiple (i d : M) (dn:d≠Z) (di:d≤ₚi) :
    remM (factorialM i) d=Z := by
  rw [factorialEq]
  have predLt : P d<ₚi := by rw [←pos dn] at di; exact di
  apply prodMultiple _ _ i (P d) d dn predLt
  rw [incE,Equations.proj]
  change remM (S (P d)) d=Z
  rw [pos dn]
  simpa only [mulMOneLeft] using remMulZero O d dn

#print axioms prodMultiple
#print axioms sumContains
#print axioms factorialMultiple
end Aperture.PRA.Packed
