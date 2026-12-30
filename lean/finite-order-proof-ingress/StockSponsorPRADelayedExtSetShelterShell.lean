import StockSponsorPRADelayedExtBound

/-! Historical set-case shelter, after the two genuinely computed MOVE
trees are returned. Both signed branch roofs retain the original
ordered C and carry opposite assumption/goal. No move output checking
is assumed by the emitter; the checker theorem states it separately. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtSetShelterShell
open Aperture.PRA
open ExtShell (arrM impFM impExact rightFM roofOfOwned)
variable {M : Type} [Ops M] [Model M]

def afterA (s openA C : M) := consN (sNegM (eAllM s openA)) C
def middle (z fa gb D : M) :=
  let I := eConjM (arrM fa gb) (arrM gb fa)
  rightFM z I (consN (sNegM (arrM z I)) D)

def leftRoof (s openA z fa gb C : M) :=
  let F := middle z fa gb (afterA s openA C)
  rightFM fa gb (consN (sNegM (arrM fa gb)) F)

def rightRoof (s openA z fa gb C : M) :=
  let F := middle z fa gb (afterA s openA C)
  rightFM gb fa (consN (sNegM (arrM gb fa)) F)

def shelter (s matrix openA z fa gb C p q : M) :=
  let f := arrM fa gb
  let g := arrM gb fa
  let D := afterA s openA C
  trFreshM s (eAllM s matrix) (brRoofM C)
    (trFreshM s openA (brRoofM D)
      (impFM z (eConjM f g) (trAndFM f g (impFM fa gb p) (impFM gb fa q))))

private theorem here (u C : M) : memM u (consN u C) = O := by
  rw [memM_cons,ite_eq_left rfl]

theorem exact {s matrix openA z fa gb C p q : M}
    (own : memM (sNegM (eAllM s (eAllM s matrix))) C = O)
    (openFirst : plugM (ePM s (brRoofM C)) Z (eAllM s matrix) = eAllM s openA)
    (openSecond : plugM (ePM s (brRoofM (afterA s openA C))) Z openA =
      arrM z (eConjM (arrM fa gb) (arrM gb fa)))
    (left : treeCheckM p (leftRoof s openA z fa gb C) = O)
    (right : treeCheckM q (rightRoof s openA z fa gb C) = O) :
    treeCheckM (shelter s matrix openA z fa gb C p q) C = O := by
  unfold shelter
  refine treeCheck_fresh own (roofOfOwned own) (leR _) ?_
  rw [openFirst]
  change treeCheckM _ (afterA s openA C) = O
  have ownSecond : memM (sNegM (eAllM s openA)) (afterA s openA C) = O := here _ _
  refine treeCheck_fresh ownSecond (roofOfOwned ownSecond) (leR _) ?_
  rw [openSecond]
  refine impExact (here _ _) ?_
  refine treeCheck_andF (here _ _) (impExact (here _ _) ?_) (impExact (here _ _) ?_)
  · exact left
  · exact right

#print axioms exact
end StockSponsor.PRA.Delayed.ExtSetShelterShell
