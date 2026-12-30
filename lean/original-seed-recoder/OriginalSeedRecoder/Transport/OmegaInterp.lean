import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaTermM
import OriginalSeedRecoder.Transport.ReviewChange
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

def leaf (t s x y : M) := cond t bot (eqv t O (equal s x y) (mem s x y))
def connective (t x y : M) := eqv t (lit 4) (arr x y) (eqv t (lit 5) (conj x y) (disj x y))
def quantify (t s a : M) := eqv t (lit 7) (quant s a) (neg (quant s (neg a)))
def close (t x y : M) := eqv t (lit 3) (neg y)
  (less t (lit 7) (connective t x y) (quantify t x y))

def formula : Diagram where
  atom := leaf (F (F sym)) (F (G (F sym)))
    (tm (G sym) (F (G (G (F sym))))) (tm (G sym) (G (G (G (F sym)))))
  shift := enter (G sym) (F sym)
  close := close (F sym) (F (G sym)) (G (G sym))

def interp (e a : M) := readN formula e a
def depth (a : M) := height (interp Z a)

@[omega_quote] theorem qreadN (D : Diagram) (a b : PR 1) (u : M) :
    at1 (readN D a b) u = readN D (at1 a u) (at1 b u) := by
  simp only [readN,result,quadruple,omega_quote]
@[omega_quote] theorem qinterp (a b : PR 1) (u : M) :
    at1 (interp a b) u = interp (at1 a u) (at1 b u) := by simp only [interp,omega_quote]
@[omega_quote] theorem qdepth (a : PR 1) (u : M) :
    at1 (depth a) u = depth (at1 a u) := by simp only [depth,omega_quote]
declare_model_quote qleaf for leaf [a, b, c, d]
declare_model_quote qconnective for connective [a, b, c]
declare_model_quote qquantify for quantify [a, b, c]
declare_model_quote qclose for close [a, b, c]

theorem interpLeaf {t : M} (h : t <ₚ lit 3) (e d : M) : interp e (pairN t d) =
    leaf t (F d) (tm e (F (G d))) (tm e (G (G d))) := by
  rw [interp,Printer.readLeaf _ h]
  simp only [formula,omega_quote,fstPair,sndPair]
theorem interpNeg (e a : M) : interp e (pairN (lit 3) a) = neg (interp e a) := by
  rw [interp,Printer.readNeg]
  simp only [Printer.closeD,formula,omega_quote,fstPair,sndPair,close,eqvHit _ _ rfl,interp]
theorem interpPair {t : M} (lo : lit 3 <ₚ t) (hi : t <ₚ lit 7) (e d : M) :
    interp e (pairN t d) = connective t (interp e (F d)) (interp e (G d)) := by
  rw [interp,Printer.readPair _ lo hi]
  simp only [Printer.closeD,formula,omega_quote,fstPair,sndPair,close,eqvMiss _ _ (ltNe lo).symm,
    small hi,interp]
theorem interpQuant {t : M} (h : lit 7 ≤ₚ t) (e d : M) :
    interp e (pairN t d) = quantify t (F d) (interp (enter e (F d)) (G d)) := by
  have g := leTrans (ltLit (show 3 < 7 by decide)) h
  rw [interp,Printer.readQuant _ h]
  simp only [Printer.closeD,Printer.shiftD,formula,omega_quote,fstPair,sndPair,close,
    eqvMiss _ _ (ltNe g).symm,large h,interp]

theorem interpBot (e : M) : interp e Z = bot := by
  rw [←Checker.zeroPair,interpLeaf (t:=Z) (ltLit (show 0 < 3 by decide)),leaf,condZ]
theorem interpEq (e s x y : M) :
    interp e (pairN O (pairN s (pairN x y))) = equal s (tm e x) (tm e y) := by
  rw [interpLeaf (t:=O) (ltLit (show 1 < 3 by decide)),leaf,fstPair,sndPair,fstPair,sndPair,
    eqvHit _ _ rfl];exact condS ..
theorem interpMem (e s x y : M) :
    interp e (pairN (lit 2) (pairN s (pairN x y))) = mem s (tm e x) (tm e y) := by
  have h := (ltNe (ltLit (M:=M) (show 1 < 2 by decide))).symm
  rw [interpLeaf (ltLit (show 2 < 3 by decide)),leaf,fstPair,sndPair,fstPair,sndPair,
    eqvMiss _ _ (show (lit 2 : M) ≠ O from h)];exact condS ..

#print axioms interpLeaf
#print axioms interpQuant
#print axioms interpMem
end Aperture.PRA.Finite.View
