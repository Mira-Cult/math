import PRALogic.ModelAutomation.ParametricCourse

/-! Shared parameterized constructor readback for the exact PA syntax
substitution, free-variable and capture-tests. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace Aperture.PRA.Packed.Course.ParamRow
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course
open Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local simp] oneE twoE fE gE fstPair sndPair constE Equations.proj Equations.zero chooseE incE condZ pairE

@[local simp] theorem litEqM (a b : Nat) : ((lit a:M)=lit b) ↔ a=b := ⟨litInjective _ _,fun h=>congrArg lit h⟩
@[local simp] theorem litNZ (k : Nat) (h : k≠0) : (lit k:M)≠Z := fun e=>h ((litEqM k 0).mp e)

theorem rightStrict (i a : M) (hi : i≠Z) : a<ₚ pairN i a := by
  obtain ⟨j,rfl⟩ := casesZS i |>.resolve_left hi
  unfold pairN
  rw [addSucc,triS,addSucc]
  exact leSucc (leParts' _ _)

def pRow (s : PR 3) (i a : M) := push a (push i (push (at2 (paramTablePR s) i a) Fin.elim0))
def pParam := PR.proj (0:Fin 3)
def pI := PR.proj (1:Fin 3)
def pTable := PR.proj (2:Fin 3)
def pK := one first pI
def pA := one second pI
def pL := one first pA
def pR := one second pA
def pX := one first pParam
def pT := one second pParam
def pLook (a : PR 3) := lookupPrev pTable pI a

@[local simp] theorem rowParam (s : PR 3) (i a : M) : Aperture.PRA.eval pParam (pRow s i a)=a := by rw [pParam,Equations.proj];rfl
@[local simp] theorem rowI (s : PR 3) (i a : M) : Aperture.PRA.eval pI (pRow s i a)=i := by rw [pI,Equations.proj];rfl
@[local simp] theorem rowPK (s : PR 3) (k a u : M) : Aperture.PRA.eval pK (pRow s (pairN k a) u)=k := by simp [pK]
@[local simp] theorem rowPA (s : PR 3) (k a u : M) : Aperture.PRA.eval pA (pRow s (pairN k a) u)=a := by simp [pA]
@[local simp] theorem rowPL (s : PR 3) (k a b u : M) : Aperture.PRA.eval pL (pRow s (pairN k (pairN a b)) u)=a := by simp [pL]
@[local simp] theorem rowPR (s : PR 3) (k a b u : M) : Aperture.PRA.eval pR (pRow s (pairN k (pairN a b)) u)=b := by simp [pR]
@[local simp] theorem rowPX (s : PR 3) (i x t : M) : Aperture.PRA.eval pX (pRow s i (pairN x t))=x := by simp [pX]
@[local simp] theorem rowPT (s : PR 3) (i x t : M) : Aperture.PRA.eval pT (pRow s i (pairN x t))=t := by simp [pT]

theorem paramPrior (s : PR 3) (i u : M) (a : PR 3) (ha : Aperture.PRA.eval a (pRow s i u)<ₚ i) :
    Aperture.PRA.eval (pLook a) (pRow s i u)=at2 (paramCoursePR s) (Aperture.PRA.eval a (pRow s i u)) u :=
  paramLookup _ _ _ _ s u (by rw [pTable,pI,Equations.proj,Equations.proj];rfl) (by rw [rowI];exact ha)

theorem paramLookA (s : PR 3) (k a u : M) (hk : k≠Z) : Aperture.PRA.eval (pLook pA) (pRow s (pairN k a) u)=at2 (paramCoursePR s) a u := by
  rw [paramPrior,rowPA]
  rw [rowPA];exact rightStrict _ _ hk

theorem paramLookL (s : PR 3) (k a b u : M) (hk : k≠Z) : Aperture.PRA.eval (pLook pL) (pRow s (pairN k (pairN a b)) u)=at2 (paramCoursePR s) a u := by
  rw [paramPrior,rowPL]
  rw [rowPL];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ hk)

theorem paramLookR (s : PR 3) (k a b u : M) (hk : k≠Z) : Aperture.PRA.eval (pLook pR) (pRow s (pairN k (pairN a b)) u)=at2 (paramCoursePR s) b u := by
  rw [paramPrior,rowPR]
  rw [rowPR];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ hk)


end Aperture.PRA.Packed.Course.ParamRow
