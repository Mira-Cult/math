import OrdinalAnalysisAdaptersACA0WOP436.OmegaWordModel

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent.WordModel
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open OrdinalProperties.Goodstein.Model
open BeeperPA.Ordinal.Coding.Model
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def runEndProgram : PR 3 :=
  add (.proj 1) (two leadCountProgram (two (iterate tails) (.proj 1) (.proj 0)) (.proj 2))

def runEnd (w k e:M):M := k⊕ₚleadCount (drop k w) e

theorem runEndModel (w k e:M):at3 runEndProgram w k e=runEnd w k e:=by
  unfold at3 runEndProgram
  rw [addE,Equations.proj,twoE,twoE,Equations.proj,Equations.proj,Equations.proj,iterE]
  rfl

theorem dropPlus (a i j:M):drop (i⊕ₚj) a=drop j (drop i a):=runPlus tails i j a

theorem slotPlus (a i j:M):slot (i⊕ₚj) a=slot j (drop i a):=by
  unfold slot;rw [dropPlus]

theorem runEndPositive (w k e:M)(live:k<ₚlengthM w)(headEq:slot k w=e):
    k<ₚrunEnd w k e:=by
  have nz := (lenLive k w).mp live
  have posc:leadCount (drop k w) e≠Z:=by
    rw [←headEq];exact leadCountPositive _ nz
  unfold runEnd
  rw [←pos posc,addS,←addSucc]
  exact leParts _ _

theorem runEndPrefix (w k e i:M)(ki:k≤ₚi)(lt:i<ₚrunEnd w k e):
    i<ₚlengthM w∧slot i w=e:=by
  let q:=i⊖ₚk
  have eq:k⊕ₚq=i:=invSub _ _ ki
  have small:q<ₚleadCount (drop k w) e:=by
    rcases leOrLt (leadCount (drop k w) e) q with le|h
    · have ge:=leAddLeft k le
      rw [eq] at ge
      exact False.elim (notLT _ (leTrans lt ge))
    · exact h
  have h:drop q (drop k w)≠Z∧slot q (drop k w)=e:=
    (leadCountSpec _ _).1 q small
  have live:=h.1
  rw [←dropPlus,eq] at live
  have ee:=h.2
  rw [←slotPlus,eq] at ee
  exact ⟨(lenLive _ _).mpr live,ee⟩

theorem runEndBound (w k e:M)(live:k<ₚlengthM w):
    runEnd w k e≤ₚlengthM w:=by
  rcases leOrLt (runEnd w k e) (lengthM w) with h|h
  · exact h
  · have t:=runEndPrefix w k e (lengthM w) (leTrans (leStep _) live) h
    exact False.elim (notLT _ t.1)

theorem runEndNext (w k e:M)(live:runEnd w k e<ₚlengthM w):
    slot (runEnd w k e) w≠e:=by
  intro h
  have nz:drop (runEnd w k e) w≠Z:=(lenLive _ _).mp live
  unfold runEnd at nz h
  rw [dropPlus] at nz
  rw [slotPlus] at h
  exact (leadCountSpec _ _).2 ⟨nz,h⟩

#print axioms runEndPositive
#print axioms runEndPrefix
#print axioms runEndBound
#print axioms runEndNext
end L2Logic.OmegaExponent.WordModel
