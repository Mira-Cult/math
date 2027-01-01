import GradedClockArithmetic.ClosedOpening.ModelLink

/-! Gap and pin maps in arbitrary PRA models. All depths, flags and
ages range over the model, not the embedded standard numerals. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.Physical
open Aperture.PRA Aperture.PRA.Packed Aperture.Graded.ArrowFloor.Arithmetic
open Aperture.Graded.ArrowFloor.Model Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

theorem gapZero : gapAt (Z:M) = shift O := by
  unfold gapAt shift
  rw [runZ]
  change lit (Aperture.Batch.encode 0 (Aperture.Batch.encode 1 0)) = pairN Z (pairN O Z)
  rw [litPair,litPair]
  rfl

theorem gapSucc (z : M) : gapAt (S z) = liftAt Z (gapAt z) := by
  unfold gapAt
  rw [runS]
  unfold at1
  rw [liftAtE,constE,Equations.proj]
  rfl

theorem gapDepth (z : M) : F (gapAt z) = z ∧ F (G (gapAt z)) = O := by
  refine Model.induction (fun z => F (gapAt z) = z ∧ F (G (gapAt z)) = O)
    (by unfold gapAt; pra_matrix) ?_ ?_ z
  · rw [gapZero,shift,fstPair,sndPair,fstPair]
    exact ⟨rfl,rfl⟩
  · intro z ih
    rw [gapSucc,liftAt,fstPair,sndPair,fstPair,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

def gapFlags (z : M) := G (G (gapAt z))

theorem flagsZero : gapFlags (Z:M) = Z := by
  rw [gapFlags,gapZero,shift,sndPair,sndPair]

theorem flagsSucc (z : M) : gapFlags (S z) = consN Z (gapFlags z) := by
  rw [gapFlags,gapSucc,liftAt,sndPair,sndPair]
  rfl

theorem flagsTail (z : M) : tail (gapFlags z) = gapFlags (P z) := by
  rcases casesZS z with e|⟨a,e⟩
  · rw [e,flagsZero,predZ,flagsZero]
    exact (show tail (Z:M) = Z from by unfold tail; rw [predZ,sndZ])
  · rw [e,flagsSucc,tailCons,predS]

theorem flagsHead (z : M) : head (gapFlags z) = Z := by
  rcases casesZS z with e|⟨a,e⟩
  · rw [e,flagsZero]
    unfold head
    rw [predZ,fstZ]
  · rw [e,flagsSucc,headCons]

theorem flagsDrop (z i : M) : run tails i (gapFlags z) = gapFlags (z ⊖ₚ i) := by
  refine Model.induction (fun i => run tails i (gapFlags z) = gapFlags (z ⊖ₚ i))
    (by unfold gapFlags gapAt; pra_matrix) ?_ ?_ i
  · rw [runZ,subZ]
  · intro i ih
    rw [runS,ih,subS]
    unfold at1 tails
    rw [tailE,Equations.proj]
    change tail (gapFlags (z ⊖ₚ i)) = gapFlags (P (z ⊖ₚ i))
    exact flagsTail _

theorem flagsGet (z i : M) : getAt (gapFlags z) i = Z := by
  rw [getAt,flagsDrop,flagsHead]

/-- Exact all-model arithmetic formula for the actual gap program. -/
theorem gapLink (r c z i : M) :
    linkAt r c (gapAt z) i =
      less i z (S i) (cond r (S (S i)) (less i (S z) Z i)) := by
  unfold linkAt
  dsimp only
  rw [(gapDepth z).1,(gapDepth z).2]
  change less i z (cond (getAt (gapFlags z) i) (S i) _) _ = _
  rw [flagsGet,condZ,show (i ⊕ₚ O) = S i from by rw [O,addS,addZ],
    show (z ⊕ₚ O) = S z from by rw [O,addS,addZ]]
  rcases leOrLt z i with h | h
  · rw [large h,large h]
    by_cases dir : r = Z
    · rw [dir,condZ,condZ]
    · rw [condNZ dir,condNZ dir]
      rcases leOrLt (S z) i with high | low
      · rw [large high,large high]
        have nz : i ≠ Z := fun e => noSuccZ _ (e ▸ high)
        rw [O,subS,subZ,pos nz]
      · rw [small low,small low]
  · rw [small h,small h]

theorem gapBelow (r c z i : M) (h : i <ₚ z) :
    linkAt r c (gapAt z) i = S i := by rw [gapLink,small h]

theorem gapForward (c z i : M) (h : z ≤ₚ i) :
    linkAt Z c (gapAt z) i = S (S i) := by rw [gapLink,large h,condZ]

theorem gapRemoved (r c z : M) (h : r ≠ Z) :
    linkAt r c (gapAt z) z = Z := by
  rw [gapLink,large (leR _),condNZ h,small (leR _)]

theorem gapBackward (r c z i : M) (dir : r ≠ Z) (h : z <ₚ i) :
    linkAt r c (gapAt z) i = i := by
  rw [gapLink,large (leTrans (leStep _) h),condNZ dir,large h]

theorem shiftLink (r c z i : M) :
    linkAt r c (shift z) i =
      cond r (S (i ⊕ₚ z)) (less i z Z (S (i ⊖ₚ z))) := by
  rw [shift,linkFormula,large (leZ _),addZero]

theorem pinZero (r c z i : M) :
    linkAt r c (pin Z z) i =
      cond r (S (i ⊕ₚ z)) (less i z Z (S (i ⊖ₚ z))) := by
  rw [pin,condZ,shiftLink]

theorem liftFlagZero (r c f m : M) :
    linkAt r c (liftAt f m) Z = linkFlag c f Z := by
  unfold liftAt
  rw [linkFormula,small (leSucc (leZ _)),getZero]

/-- At a nonzero pin color the fresh slot is governed by the original
color-flag check, not silently treated as an ordinary shift. -/
theorem pinFlag (r c f z : M) (hf : f ≠ Z) :
    linkAt r c (pin f z) Z = linkFlag c f Z := by
  rw [pin,condNZ hf,liftFlagZero]

theorem pinOldAge (r c f z i : M) (hf : f ≠ Z) :
    linkAt r c (pin f z) (S i) =
      cond (linkAt r c (shift (P z)) i) Z (S (linkAt r c (shift (P z)) i)) := by
  rw [pin,condNZ hf,liftAgeAny]

#print axioms pinOldAge
#print axioms gapDepth
#print axioms flagsGet
#print axioms gapLink
#print axioms pinZero
#print axioms pinFlag
end Aperture.Graded.Port.Numerical.Physical
