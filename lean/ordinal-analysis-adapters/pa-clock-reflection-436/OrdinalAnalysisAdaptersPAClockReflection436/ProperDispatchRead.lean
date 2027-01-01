import OrdinalAnalysisAdaptersPAClockReflection436.ProperDispatchCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]

def tableReadPR : PR 3:=lookupPrev (.proj 0) (.proj 1) (.proj 2)
def tableRead (w n i:M):M:=at3 tableReadPR w n i

theorem tableReadExact (s:PR 3)(a n i:M)(hi:i<ₚn):
    tableRead (at2 (paramTablePR s) n a) n i=at2 (paramCoursePR s) i a := by
  unfold tableRead tableReadPR at3
  have e:=paramLookup (.proj 0) (.proj 1) (.proj 2)
    (push (at2 (paramTablePR s) n a) (push n (push i Fin.elim0))) s a (by simp only [Equations.proj]; rfl) (by simp only [Equations.proj]; exact hi)
  rw [Equations.proj] at e
  have e2:push (at2 (paramTablePR s) n a) (push n (push i Fin.elim0)) (2:Fin 3)=i:=rfl
  rw [e2] at e
  exact e

def fixedTable (L:CoreLeafOps)(N q:M):M:=at2 (paramTablePR (dispatchRow L)) q N
def fixedParam (L:CoreLeafOps)(N q:M):M:=pairN q (pairN (fixedTable L N q) N)
def fixedRow (L:CoreLeafOps)(N q:M):M:=at2 (paramCoursePR (dispatchRow L)) q N
def fixedCell (L:CoreLeafOps)(N q j:M):M:=at3 (dispatchCell L) (fixedParam L N q) j
    (at2 (paramTablePR (dispatchCell L)) j (fixedParam L N q))

/-- Independent of the inner scan's actual stored history: its value
is determined by the outer prior rows, code and selected index. -/
theorem fixedRowExact (L:CoreLeafOps)(N q:M):
    fixedRow L N q=at2 (paramTablePR (dispatchCell L)) (S N) (fixedParam L N q) := by
  unfold fixedRow fixedParam fixedTable
  rw [paramCourseExact]
  unfold dispatchRow at3
  rw [twoE,incE,Equations.proj,pairE,pairE,Equations.proj,Equations.proj,Equations.proj]
  rfl

theorem fixedRowRead (L:CoreLeafOps)(N q j:M)(hj:j<ₚS N):
    tableRead (fixedRow L N q) (S N) j=fixedCell L N q j := by
  rw [fixedRowExact,tableReadExact _ _ _ _ hj,paramCourseExact]
  rfl

theorem fixedOldRead (L:CoreLeafOps)(N q p j:M)(hp:p<ₚq)(hj:j<ₚS N):
    tableRead (tableRead (fixedTable L N q) q p) (S N) j=fixedCell L N p j := by
  unfold fixedTable
  rw [tableReadExact _ _ _ _ hp]
  exact fixedRowRead L N p j hj

theorem dispatchBoundRead (q j:M):Aperture.PRA.at2 dispatchBound q j=S (q⊕ₚj) := by
  unfold dispatchBound at2
  rw [incE,addE,Equations.proj,Equations.proj]
  rfl

theorem dispatchRead (L:CoreLeafOps)(q j:M):
    at2 (dispatchPR L) q j=fixedCell L (S (q⊕ₚj)) q j := by
  let N:=S (q⊕ₚj)
  unfold dispatchPR at2
  dsimp only
  rw [Aperture.PRA.Packed.Course.lookupExact,incE,twoE,Equations.proj,Equations.proj]
  change Aperture.PRA.Packed.head (Aperture.PRA.Packed.run tails (P (S (Aperture.PRA.at2 dispatchBound q j)) ⊖ₚ j)
    (at2 (paramCoursePR (dispatchRow L)) q (Aperture.PRA.at2 dispatchBound q j)))=_
  rw [dispatchBoundRead]
  have h:j<ₚS N:=by
    have z: (Z:M)≤ₚq:=leZ _
    have hz:=leAddRight z j
    rw [addZero] at hz
    exact leTrans (leSucc hz) (leStep N)
  have hread:=fixedRowRead L N q j h
  unfold tableRead tableReadPR at3 at hread
  rw [Aperture.PRA.Packed.Course.lookupExact,Equations.proj,Equations.proj,Equations.proj] at hread
  exact hread
#print axioms dispatchRead
#print axioms fixedOldRead
end PALogic.Spec.PA.Signed.Preproof
