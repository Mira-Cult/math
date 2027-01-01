import OrdinalAnalysisAdaptersPAClockReflection436.LiteralDiagonal
import OrdinalAnalysisAdaptersPAClockReflection436.CNFAppendDomainModel

/-! Exact course-table and stack-step equations in arbitrary PRA models. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
def dataM (a n : M) := at2 dataPR a n
def fundM (a n : M) := G (dataM a n)
def succM (a n : M) := F (dataM a n)
def copiesM (n a r : M) := at3 copiesPR n a r

theorem copiesZero (a r : M) : copiesM Z a r=r := by
  unfold copiesM at3 copiesPR
  rw [Equations.recZ,Equations.proj]
  rfl

theorem copiesSucc (n a r : M) : copiesM (S n) a r=consN a (copiesM n a r) := by
  unfold copiesM at3 copiesPR
  rw [Equations.recS,pushPR,incE,pairE,Equations.proj,Equations.proj]
  rfl

theorem dataZero (n : M) : dataM Z n=Z := by
  unfold dataM dataPR
  rw [paramCourseExact]
  unfold at3 tabStep
  rw [chooseE,Equations.proj]
  change cond Z _ _=Z
  rw [condZ,Equations.zero]

theorem nodeModel {k : Nat} (n e r l t : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (nodePR n e r l t) v =
      if Aperture.PRA.eval r v=Z then
        if Aperture.PRA.eval e v=Z then pairN O Z else
          pairN Z (if F (Aperture.PRA.eval l v)=Z then consN (G (Aperture.PRA.eval l v)) Z
            else copiesM (S (Aperture.PRA.eval n v)) (G (Aperture.PRA.eval l v)) Z)
      else pairN (F (Aperture.PRA.eval t v)) (consN (Aperture.PRA.eval e v) (G (Aperture.PRA.eval t v))) := by
  unfold nodePR pushPR
  simp only [chooseE,pairE,oneE,incE,constE,Equations.zero,threeE,fE,gE]
  by_cases hr : Aperture.PRA.eval r v=Z
  · rw [ite_eq_left hr,hr,condZ]
    by_cases he : Aperture.PRA.eval e v=Z
    · rw [ite_eq_left he,he,condZ];rfl
    · rw [condNZ he,ite_eq_right he]
      by_cases hl : F (Aperture.PRA.eval l v)=Z
      · rw [ite_eq_left hl,hl,condZ];rfl
      · rw [condNZ hl,ite_eq_right hl];rfl
  · rw [condNZ hr,ite_eq_right hr];rfl

theorem dataCons (n e r : M) :
    dataM (consN e r) n =
      if r=Z then if e=Z then pairN O Z else
        pairN Z (if succM e n=Z then consN (fundM e n) Z else copiesM (S n) (fundM e n) Z)
      else pairN (succM r n) (consN e (fundM r n)) := by
  unfold dataM dataPR
  rw [paramCourseExact]
  let i := consN e r
  let v := push n (push i (push (at2 (paramTablePR tabStep) i n) Fin.elim0))
  have v1 : v 1=i := rfl
  have v2 : v 2=at2 (paramTablePR tabStep) i n := rfl
  change Aperture.PRA.eval tabStep v=_
  unfold tabStep
  rw [chooseE,Equations.proj,v1,condNZ (show i≠Z from Equations.nz _)]
  -- Evaluate the node's five arguments before reading the two branches.
  have he : Aperture.PRA.eval (one first (one pred (.proj 1:PR 3))) v=e := by
    rw [oneE,oneE,Equations.proj,v1,fE,predE];change F (P (consN e r))=e
    exact headCons e r
  have hr : Aperture.PRA.eval (one second (one pred (.proj 1:PR 3))) v=r := by
    rw [oneE,oneE,Equations.proj,v1,gE,predE];change G (P (consN e r))=r
    exact tailCons e r
  have hl : Aperture.PRA.eval (lookupPrev (.proj 2:PR 3) (.proj 1) (one first (one pred (.proj 1)))) v=dataM e n := by
    rw [paramLookup _ _ _ _ tabStep n]
    · rw [he];rfl
    · rw [Equations.proj,Equations.proj,v1,v2]
    · rw [he,Equations.proj,v1];exact leSucc (fstSmall _ _)
  have ht : Aperture.PRA.eval (lookupPrev (.proj 2:PR 3) (.proj 1) (one second (one pred (.proj 1)))) v=dataM r n := by
    rw [paramLookup _ _ _ _ tabStep n]
    · rw [hr];rfl
    · rw [Equations.proj,Equations.proj,v1,v2]
    · rw [hr,Equations.proj,v1];exact consGrows e r
  rw [nodeModel,he,hr,hl,ht,Equations.proj]
  rfl

#print axioms copiesZero
#print axioms copiesSucc
#print axioms dataCons
end Aperture.PRA.LiteralDiagonal.Model
