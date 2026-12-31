import ArithmeticCoding.ParametricCourse
import ArithmeticCoding.IndexedCourse
import PRALogic.ModelAutomation.PackedRows

/-! Exact arbitrary-model recurrence of the actual ArithmeticCoding
parameterized course programs. Their public argument order is [n,a]
and their actual step order is [a,n,table]. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.Packed.Parametric
open Bridge Code Rows
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

theorem threeEActual {k : Nat} (f : PR 3) (a b c : PR k) (xs : Fin k→M) :
    eval (three f a b c) xs=at3 f (eval a xs) (eval b xs) (eval c xs) := by
  unfold three at3
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.cases rfl (fun w=>Fin.elim0 w) z) j) i

def tableM (s : PR 3) (a n : M) := at2 (paramTablePR s) n a
def courseM (s : PR 3) (a n : M) := at2 (paramCoursePR s) n a

theorem tableZero (s : PR 3) (a : M) : tableM s a Z=Z := by
  unfold tableM at2 paramTablePR
  rw [Equations.recZ,Equations.zero]

theorem tableSucc (s : PR 3) (a n : M) :
    tableM s a (S n)=consN (at3 s a n (tableM s a n)) (tableM s a n) := by
  unfold tableM at2 paramTablePR
  rw [Equations.recS,incE,pairE,threeEActual]
  simp only [Equations.proj,push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]
  rfl

theorem courseEq (s : PR 3) (a n : M) :
    courseM s a n=at3 s a n (tableM s a n) := by
  unfold courseM at2 paramCoursePR
  rw [headE,twoE,incE,Equations.proj,Equations.proj]
  change head (tableM s a (S n))=_
  rw [tableSucc,headCons]

theorem tableDrop (s : PR 3) (a n i : M) (h : i≤ₚ n) :
    drop i (tableM s a n)=tableM s a (n⊖ₚ i) := by
  revert h
  refine Model.induction (fun j=>j≤ₚ n→drop j (tableM s a n)=tableM s a (n⊖ₚ j))
    (by unfold tableM drop; pra_matrix) ?_ ?_ i
  · intro _; rw [dropZ,subZ]
  · intro j ih h
    rw [dropS,ih (leTrans (leStep _) h),ltDiff h,tableSucc,tailCons]

theorem tableSlot (s : PR 3) (a n i : M) (h : i<ₚ n) :
    slot i (tableM s a n)=courseM s a (n⊖ₚ S i) := by
  unfold slot
  rw [tableDrop s a n i (leTrans (leStep _) h),ltDiff h,tableSucc,headCons,courseEq]

theorem lookupPrevM {k : Nat} (state time key : PR k) (xs : Fin k→M) :
    eval (lookupPrev state time key) xs=slot (P (eval time xs)⊖ₚ eval key xs) (eval state xs) := by
  unfold lookupPrev
  rw [headE,twoE,subE,oneE,predE,iterE]
  rfl

theorem previousCorrect (s : PR 3) (a n j : M) (h : j<ₚ n) :
    slot (P n⊖ₚ j) (tableM s a n)=courseM s a j := by
  have hn : n≠Z:=fun e=>noSuccZ _ (e ▸ h)
  have e : P n⊖ₚ j=n⊖ₚ S j := by rw [← pos hn,subSS,predS]
  rw [e,tableSlot s a n _ (reflectLt h),reflectTwice h]

#print axioms previousCorrect
end Aperture.PRA.Packed.Parametric
