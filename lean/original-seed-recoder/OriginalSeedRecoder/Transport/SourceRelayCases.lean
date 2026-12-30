import OriginalSeedRecoder.Transport.SourceRelayInd

/-! Checking the two unequal edge labels of the traversal. A recursive
    call gets exactly the value produced by its immediate predecessor. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)


open JourneyLaw
variable {L : PR 1} {v d c n f r b z w x y : M}

def BaseCase (L : PR 1) (M : Type) [Ops M] [Model M] :=
  ∀ (v d c n f r b z w t a : M), t <ₚ lit 3 →
    Permit v d c n f r b z (pairN t a) w (at1 L (pairN (pairN t a) (bag v n f r b z w)))

theorem atomStep (h : BaseCase L M) {t : M} (e : t <ₚ lit 3) :
    want L d c (pairN t x) (bag v n f r b z w) := by
  rw [want,restored,leafJ _ e]
  have p := h v d c n f r b z w t x e
  rcases Cursor.tri e with rfl|rfl|rfl
  · rw [takeLeaf L (low (show 0 ≤ 8 by decide))];exact p
  · rw [takeLeaf L (low (show 1 ≤ 8 by decide))];exact p
  · rw [takeLeaf L (low (show 2 ≤ 8 by decide))];exact p

theorem negStep (ih : Sub L d c (pairN (lit 3) x) (bag v n f r b z w)) :
    want L d c (pairN (lit 3) x) (bag v n f r b z w) := by
  have a := ih .neg (by rw [call,sndPair,stage,fstPair];exact Checker.smaller (leR _))
  simp only [call,atStage,restored,want,grab,sndPair] at a
  have t : Arm (lit 3 : M) 3 := low (by decide)
  rw [want,restored,negJ]
  simp only [takeFirst L t,takeSingle L t,grab,splice]
  exact negativeT a

theorem impStep (ih : Sub L d c (bin 4 x y) (bag v n f r b z w)) :
    want L d c (bin 4 x y) (bag v n f r b z w) := by
  have lo := ltLit (M:=M) (show 3 < 4 by decide)
  have hi := ltLit (M:=M) (show 4 < 7 by decide)
  have smallCode := Checker.smaller (d:=pairN x y) (leTrans (leStep _) lo)
  have a := ih .impL (by
    simp only [call,firstCall,bin,stage,fstPair,sndPair]
    exact leTrans (leSucc (by simpa only [fstPair] using fieldL (pairN x y))) smallCode)
  have e := ih .impR (by
    simp only [call,secondCall,bin,stage,fstPair,sndPair]
    exact leTrans (leSucc (by simpa only [sndPair] using fieldR (pairN x y))) smallCode)
  simp only [call,firstCall,secondCall,bin,atStage,restored,want,grab,hand,fstPair,sndPair] at a e
  have t : Arm (lit 4 : M) 4 := low (by decide)
  rw [bin,want,restored,pairJ _ lo hi]
  simp only [takeFirst L t,takeSecond L t,takeDouble L t,grab,hand,splice,fstPair,sndPair]
  exact arrowT a e

theorem andStep (ih : Sub L d c (bin 5 x y) (bag v n f r b z w)) :
    want L d c (bin 5 x y) (bag v n f r b z w) := by
  have lo := ltLit (M:=M) (show 3 < 5 by decide)
  have hi := ltLit (M:=M) (show 5 < 7 by decide)
  have smallCode := Checker.smaller (d:=pairN x y) (leTrans (leStep _) lo)
  have a := ih .andL (by
    simp only [call,firstCall,bin,stage,fstPair,sndPair]
    exact leTrans (leSucc (by simpa only [fstPair] using fieldL (pairN x y))) smallCode)
  have e := ih .andR (by
    simp only [call,secondCall,bin,stage,fstPair,sndPair]
    exact leTrans (leSucc (by simpa only [sndPair] using fieldR (pairN x y))) smallCode)
  simp only [call,firstCall,secondCall,bin,atStage,restored,want,grab,hand,fstPair,sndPair] at a e
  have t : Arm (lit 5 : M) 5 := low (by decide)
  rw [bin,want,restored,pairJ _ lo hi]
  simp only [takeFirst L t,takeSecond L t,takeDouble L t,grab,hand,splice,fstPair,sndPair]
  exact andT a e

theorem orStep (ih : Sub L d c (bin 6 x y) (bag v n f r b z w)) :
    want L d c (bin 6 x y) (bag v n f r b z w) := by
  have lo := ltLit (M:=M) (show 3 < 6 by decide)
  have hi := ltLit (M:=M) (show 6 < 7 by decide)
  have smallCode := Checker.smaller (d:=pairN x y) (leTrans (leStep _) lo)
  have a := ih .orL (by
    simp only [call,firstCall,bin,stage,fstPair,sndPair]
    exact leTrans (leSucc (by simpa only [fstPair] using fieldL (pairN x y))) smallCode)
  have e := ih .orR (by
    simp only [call,secondCall,bin,stage,fstPair,sndPair]
    exact leTrans (leSucc (by simpa only [sndPair] using fieldR (pairN x y))) smallCode)
  simp only [call,firstCall,secondCall,bin,atStage,restored,want,grab,hand,fstPair,sndPair] at a e
  have t : Arm (lit 6 : M) 6 := low (by decide)
  rw [bin,want,restored,pairJ _ lo hi]
  simp only [takeFirst L t,takeSecond L t,takeDouble L t,grab,hand,splice,fstPair,sndPair]
  exact orT a e


#print axioms impStep
#print axioms andStep
#print axioms orStep
end Relay
end Aperture.PRA.Finite.Expr.Plain
