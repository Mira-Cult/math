import PrimitiveDescent.Internal.PRDescentDescriptor

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
open Aperture.Graded.PrimitiveDescent.Syntax (depth)

theorem liftStab (g : Nat) (a : Fm) (s : SortTy) (i : Nat) :
    Source.stability (g:=g) (a.lift s i) = Source.stability a := by
  induction a generalizing i <;> simp_all [Fm.lift,Source.stability]
theorem substStab (g : Nat) (a : Fm) (s : SortTy) (i : Nat) (t : Tm) :
    Source.stability (g:=g) (a.subst s i t) = Source.stability a := by
  induction a generalizing i t <;> simp_all [Fm.subst,Source.stability]

@[simp] theorem descLift (g : Nat) (a : Fm) (s : SortTy) (i : Nat) :
    desc g (a.lift s i) = desc g a := by
  have e : depth (a.lift s i) = depth a := by
    induction a generalizing i <;> simp_all [Fm.lift,depth]
  simp only [desc,e,liftStab]
@[simp] theorem descSubst (g : Nat) (a : Fm) (s : SortTy) (i : Nat) (t : Tm) :
    desc g (a.subst s i t) = desc g a := by
  have e : depth (a.subst s i t) = depth a := by
    induction a generalizing i t <;> simp_all [Fm.subst,depth]
  simp only [desc,e,substStab]

@[simp] theorem mapLift (g : Nat) (l : List Fm) (s : SortTy) (i : Nat) :
    (l.map (Fm.lift s i)).map (desc g) = l.map (desc g) := by
  induction l <;> simp_all

#print axioms descLift
#print axioms descSubst

end Aperture.Graded.PrimitiveDescent.Walk