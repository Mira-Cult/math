import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceProfiles
import OriginalSeedRecoder.Transport.ReviewChange

/-! One skeleton step of the actual outline traversal; the proof does
    not assume the formula tag was obtained from a host datatype. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
open Exec (eqvE ltLit)
open Checker (bin)

def dLeaf (t s : M) := eqv t Z dbot (eqv t O (deq s) (dmem s))
def dPair (t x y : M) := eqv t (lit 4) (dimp x y) (eqv t (lit 5) (dand x y)
  (eqv t (lit 6) (dor x y) (eqv t (lit 7) (dall x y) (dex x y))))
def dQuant (t s y : M) := eqv t (lit 7) (dall s y) (dex s y)

theorem descLeaf {t : M} (h : t <ₚ lit 3) (d : M) :
    descN (pairN t d) = dLeaf t (F d) := by
  rw [descN,readLeaf _ h]
  simp only [outline,at1,pra_eval,eqvE];rfl

theorem descNeg (d : M) : descN (pairN (lit 3) d) = dneg (descN d) := by
  rw [descN,readNeg]
  simp only [outline,at1,closeD,pra_eval,eqvE,eqvHit _ _ rfl];rfl

theorem descPair {t : M} (l : lit 3 <ₚ t) (r : t <ₚ lit 7) (d : M) :
    descN (pairN t d) = dPair t (descN (F d)) (descN (G d)) := by
  rw [descN,readPair _ l r]
  simp only [outline,at1,closeD,pra_eval,eqvE,eqvMiss _ _ (ltNe l).symm];rfl

theorem descQuant {t : M} (l : lit 7 ≤ₚ t) (d : M) :
    descN (pairN t d) = dQuant t (F d) (descN (G d)) := by
  rw [descN,readQuant _ l]
  have k (n : Nat) (g : n < 7) : t ≠ lit n := (ltNe (leTrans (ltLit g) l)).symm
  simp only [outline,at1,closeD,shiftD,pra_eval,eqvE,eqvMiss _ _ (k 3 (by decide)),
    eqvMiss _ _ (k 4 (by decide)),eqvMiss _ _ (k 5 (by decide)),eqvMiss _ _ (k 6 (by decide))]
  rfl

theorem descZero : descN (Z:M) = dbot := by
  rw [←pairZero,descLeaf (t:=Z) (ltLit (show 0 < 3 by decide)),dLeaf,eqvHit _ _ rfl]

theorem descEq (x y : M) : descN (bin 1 x y) = deq x := by
  rw [bin,descLeaf (ltLit (show 1 < 3 by decide)),dLeaf]
  simp (config := {decide := true}) only [fstPair,show (Z:M) = lit 0 from rfl,show (O:M) = lit 1 from rfl,eqvLit,ite_true,ite_false]

theorem descMem (x y : M) : descN (bin 2 x y) = dmem x := by
  rw [bin,descLeaf (ltLit (show 2 < 3 by decide)),dLeaf]
  simp (config := {decide := true}) only [fstPair,show (Z:M) = lit 0 from rfl,show (O:M) = lit 1 from rfl,eqvLit,ite_false]

theorem descImp (x y : M) : descN (bin 4 x y) = dimp (descN x) (descN y) := by
  rw [bin,descPair (ltLit (show 3 < 4 by decide)) (ltLit (show 4 < 7 by decide)),dPair]
  simp (config := {decide := true}) only [fstPair,sndPair,eqvLit,ite_true,ite_false]

theorem descAnd (x y : M) : descN (bin 5 x y) = dand (descN x) (descN y) := by
  rw [bin,descPair (ltLit (show 3 < 5 by decide)) (ltLit (show 5 < 7 by decide)),dPair]
  simp (config := {decide := true}) only [fstPair,sndPair,eqvLit,ite_true,ite_false]

theorem descOr (x y : M) : descN (bin 6 x y) = dor (descN x) (descN y) := by
  rw [bin,descPair (ltLit (show 3 < 6 by decide)) (ltLit (show 6 < 7 by decide)),dPair]
  simp (config := {decide := true}) only [fstPair,sndPair,eqvLit,ite_true,ite_false]

theorem descAll (x y : M) : descN (bin 7 x y) = dall x (descN y) := by
  rw [bin,descQuant (leLiteral (show 7 ≤ 7 by decide)),dQuant]
  simp (config := {decide := true}) only [fstPair,sndPair,eqvLit,ite_true]

theorem descEx (x y : M) : descN (bin 8 x y) = dex x (descN y) := by
  rw [bin,descQuant (leLiteral (show 7 ≤ 8 by decide)),dQuant]
  simp (config := {decide := true}) only [fstPair,sndPair,eqvLit,ite_false]

declare_model_quote qSourcedescN for descN [x] unfolding [descN, readN, result]

declare_model_quote qSourcerowN for rowN [x] unfolding [rowN, visit, result]

declare_model_quote qSourceemitN for emitN [v, n, a, b, l, p] unfolding [emitN, visit, result]


#print axioms descQuant
#print axioms descImp
end Aperture.PRA.Finite.Expr.Plain
