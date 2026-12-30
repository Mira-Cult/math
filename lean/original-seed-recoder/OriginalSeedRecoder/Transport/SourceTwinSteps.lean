import OriginalSeedRecoder.Transport.SourceTwinInd

/-! Cursor equations on arbitrary numerical parameter packets. These
    avoid giving any semantic meaning to a malformed input word. -/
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

variable (L : PR 1) {t : M} {k : Nat} (h : Arm t k) (a p l j : M)
include h

theorem atomAt : at1 (atomJ (engine L)) (pairN (pairN t a) p) =
    at1 L (pairN (pairN (lit k) a) p) := by
  obtain ⟨v,n,f,r,b,z,w,rfl⟩ := bagAll p
  rw [takeLeaf L h]

theorem firstAt : at1 (firstJ (engine L)) (pairN (pairN t a) p) =
    restore (grab k a) p := by
  obtain ⟨v,n,f,r,b,z,w,rfl⟩ := bagAll p
  rw [takeFirst L h,restored]

theorem secondAt : at1 (secondJ (engine L)) (half (pairN (pairN t a) p) l) =
    restore (hand k a l) p := by
  obtain ⟨v,n,f,r,b,z,w,rfl⟩ := bagAll p
  rw [takeSecond L h,restored]

theorem singleAt : at1 (singleJ (engine L)) (half (pairN (pairN t a) p) l) =
    restore (splice k a l Z) p := by
  obtain ⟨v,n,f,r,b,z,w,rfl⟩ := bagAll p
  rw [takeSingle L h,restored]

theorem doubleAt : at1 (doubleJ (engine L)) (full (pairN (pairN t a) p) l j) =
    restore (splice k a l j) p := by
  obtain ⟨v,n,f,r,b,z,w,rfl⟩ := bagAll p
  rw [takeDouble L h,restored]

theorem pairAt (lo : lit 3 <ₚ t) (hi : t <ₚ lit 7) :
    let x := runJ (engine L) (F a) (restore (grab k a) p)
    let y := runJ (engine L) (G a) (restore (hand k a x) p)
    runJ (engine L) (pairN t a) p = restore (splice k a x y) p := by
  simp only [pairJ _ lo hi,firstAt L h,secondAt L h,doubleAt L h]

theorem quantAt (lo : lit 7 ≤ₚ t) :
    let x := runJ (engine L) (G a) (restore (grab k a) p)
    runJ (engine L) (pairN t a) p = restore (splice k a x Z) p := by
  simp only [quantJ _ lo,firstAt L h,singleAt L h]

#print axioms pairAt
end Relay
end Aperture.PRA.Finite.Expr.Plain
