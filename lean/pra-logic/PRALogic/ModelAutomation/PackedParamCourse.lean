import PRALogic.ModelAutomation.PackedCourse

/-! Parameterized course-of-values recursion over packed tables in arbitrary PRA models. -/
namespace FiniteTrace.PRCourse
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
noncomputable section
variable {M : Type} [Ops M] [Model M]

private def composeThree {k : Nat} (f : PR 3) (a b c : PR k) : PR k :=
  .comp f (Fin.cases a (Fin.cases b (fun _ => c)))

private theorem composeThreeE {k : Nat} (f : PR 3) (a b c : PR k) (xs : Fin k → M) :
    Aperture.PRA.eval (composeThree f a b c) xs =
      at3 f (Aperture.PRA.eval a xs) (Aperture.PRA.eval b xs) (Aperture.PRA.eval c xs) := by
  unfold composeThree at3
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.elim0 l) k) j) i

def tableParam (s : PR 3) : PR 2 := .recN .zero (inc (pair (composeThree s (.proj 1) (.proj 0) (.proj 2)) (.proj 0)))
def courseParam (s : PR 3) : PR 2 := hd (two (tableParam s) (inc (.proj 0)) (.proj 1))
def prevParam (j : PR 3) : PR 3 := hd (two (iterate tails) (sub (one pred (.proj 0)) j) (.proj 1))
def tableParamM (s : PR 3) (n p : M) := at2 (tableParam s) n p
def courseParamM (s : PR 3) (n p : M) := at2 (courseParam s) n p

theorem tableParamZero (s : PR 3) (p : M) : tableParamM s Z p=Z := by
  unfold tableParamM at2 tableParam
  rw [Equations.recZ,Equations.zero]

theorem tableParamSucc (s : PR 3) (n p : M) :
    tableParamM s (S n) p=consN (at3 s n (tableParamM s n p) p) (tableParamM s n p) := by
  unfold tableParamM at2 tableParam
  rw [Equations.recS,incE,pairE,composeThreeE]
  simp only [Equations.proj,push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,Fin.cases_succ]
  rfl
theorem courseParamEq (s : PR 3) (n p : M) :
    courseParamM s n p=at3 s n (tableParamM s n p) p := by
  unfold courseParamM at2 courseParam
  rw [headE,twoE,incE,Equations.proj,Equations.proj]
  change head (tableParamM s (S n) p)=_
  rw [tableParamSucc,headCons]

theorem dropTableParam (s : PR 3) (i n p : M) (h : i≤ₚ n) :
    drop i (tableParamM s n p)=tableParamM s (n⊖ₚ i) p := by
  revert h
  refine Model.induction (fun j => j≤ₚ n → drop j (tableParamM s n p)=tableParamM s (n⊖ₚ j) p)
    (by unfold tableParamM drop;pra_matrix) ?_ ?_ i
  · intro _;rw [dropZ,subZ]
  · intro j ih hj
    rw [dropS,ih (leTrans (leStep _) hj),ltDiff hj,tableParamSucc,tailCons]

theorem tableParamEntry (s : PR 3) (i n p : M) (h : i<ₚ n) :
    slot i (tableParamM s n p)=courseParamM s (n⊖ₚ S i) p := by
  unfold slot
  rw [dropTableParam s i n p (leTrans (leStep _) h),ltDiff h,tableParamSucc,headCons,courseParamEq]

theorem prevParamCorrectM (s : PR 3) (j : PR 3) (n p : M)
    (h : at3 j n (tableParamM s n p) p<ₚ n) :
    at3 (prevParam j) n (tableParamM s n p) p=courseParamM s (at3 j n (tableParamM s n p) p) p := by
  unfold at3 prevParam
  rw [headE,twoE,subE,oneE,predE,Equations.proj]
  simp only [Equations.proj,push,Fin.cases_zero,show (1:Fin 3)=Fin.succ 0 by rfl,Fin.cases_succ]
  change slot (P n⊖ₚ at3 j n (tableParamM s n p) p) (tableParamM s n p)=_
  have e : P n⊖ₚ at3 j n (tableParamM s n p) p=n⊖ₚ S (at3 j n (tableParamM s n p) p) := by
    have hz : n≠Z := fun e => noSuccZ _ (e ▸ h)
    conv => rhs;rw [← pos hz,subSS]
    rw [pos hz]
  rw [e,tableParamEntry _ _ _ _ (reflectLt h),reflectTwice h]
  rfl

end
end FiniteTrace.PRCourse


#print axioms FiniteTrace.PRCourse.prevParamCorrectM
