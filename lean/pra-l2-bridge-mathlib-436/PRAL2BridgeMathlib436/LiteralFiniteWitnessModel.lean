import PRAL2BridgeMathlib436.LiteralAssignmentUpdates

/-! A finite numerical collection certificate. The association word
stores one witness for each index below a bound. Its checker uses the
original primitive-recursive bounded universal operation and lookup. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric L2Logic.Arithmetized
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def witnessPoint (f : PR 3) : PR 2 :=
  three f (.proj 0) (one first (.proj 1)) (lookupPR (one second (.proj 1)) (.proj 0))

/-- Arguments: bound, parameter, finite association word. -/
def witnessGuard (f:PR 3) : PR 3 :=
  two (every (witnessPoint f)) (.proj 0) (Aperture.Code.pair (.proj 1) (.proj 2))

def witnessPush : PR 3 := inc (Aperture.Code.pair (Aperture.Code.pair (.proj 0) (.proj 1)) (.proj 2))

theorem witnessPointModel (f:PR 3) (i x w:M) :
    at2 (witnessPoint f) i (pairN x w)=at3 f i x (lookupM w i) := by
  unfold at2 witnessPoint
  rw [threeEActual,Equations.proj,oneE,Equations.proj,lookupPR,twoE,oneE,Equations.proj,Equations.proj]
  change at3 f i (F (pairN x w)) (lookupM (G (pairN x w)) i)=_
  rw [fstPair,sndPair]

theorem witnessGuardIff (f:PR 3) (n x w:M) :
    at3 (witnessGuard f) n x w=O↔∀ i,i<ₚn→at3 f i x (lookupM w i)=O := by
  unfold at3 witnessGuard
  rw [twoE,Equations.proj,pairE,Equations.proj,Equations.proj]
  change at2 (every (witnessPoint f)) n (pairN x w)=O ↔ _
  rw [everyIff]
  constructor
  · intro h i hi
    exact (witnessPointModel f i x w).symm.trans (h i hi)
  · intro h i hi
    rw [witnessPointModel]
    exact h i hi

theorem witnessPushModel (i k w:M) :
    at3 witnessPush i k w=updateWord i k w := by
  unfold at3 witnessPush
  rw [incE,pairE,pairE,Equations.proj,Equations.proj,Equations.proj]
  rfl

theorem witnessGuardBase (f:PR 3) (x w:M) :
    at3 (witnessGuard f) Z x w=O :=
  (witnessGuardIff f Z x w).mpr (fun i h=>False.elim (notLT i (leTrans h (leZ i))))

theorem witnessGuardStep (f:PR 3) (n x w k:M)
    (old:at3 (witnessGuard f) n x w=O) (new:at3 f n x k=O) :
    at3 (witnessGuard f) (S n) x (updateWord n k w)=O := by
  apply (witnessGuardIff f (S n) x _).mpr
  intro i hi
  rw [lookupUpdate]
  by_cases h:n=i
  · rw [ite_eq_left h,←h];exact new
  · rw [ite_eq_right h]
    exact (witnessGuardIff f n x w).mp old i ((ltOrEq (lePred hi)).resolve_right (fun e=>h e.symm))

#print axioms witnessGuardIff
#print axioms witnessGuardStep
end L2Logic.CodedOmega.Literal.ModelArithmetic
