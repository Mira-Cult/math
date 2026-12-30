import OriginalSeedRecoder.Transport.OmegaDepthChange
import OriginalSeedRecoder.Transport.OmegaChangeM
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

/-! Finite prefix of intervening binders. The same spine serves
numerical insertion, physical insertion and aligned substitution. -/

def spine (leaf combine : PR 1) : Fold where
  rank := F sym
  base := at1 leaf (G sym)
  left := pairN (tail (F sym)) (G sym)
  right := pairN (tail (F sym)) (G sym)
  combine := at1 combine (pairN (head (F (F sym))) (pairN (G (F sym)) (F (G sym))))

def spineAt (l j : PR 1) (p x : M) := at1 (spine l j).term (pairN p x)
theorem spineGood (l j : PR 1) : (spine l j).Good M := by
  intro u h
  simp only [Fold.weight,spine,omega_quote,fstPair] at *
  exact ⟨shortTail h,shortTail h⟩
theorem spineNil (l j : PR 1) (x : M) : spineAt l j Z x = at1 l x := by
  rw [spineAt,Fold.leaf _ (by simp only [Fold.weight,spine,omega_quote,fstPair])]
  simp only [spine,omega_quote,sndPair]
theorem spineCons (l j : PR 1) (a p x : M) :
    spineAt l j (consN a p) x = at1 j (pairN a (pairN x (spineAt l j p x))) := by
  rw [spineAt,Fold.node _ (spineGood l j)
    (by simp only [Fold.weight,spine,omega_quote,fstPair];exact Equations.nz _)]
  simp only [Binary.merge,spine,omega_quote,fstPair,sndPair,tailCons,headCons,spineAt]

def cat (p x : M) := spineAt sym (consN (F sym) (G (G sym))) p x
def countAt (p s : M) := spineAt Z
  (eqv (F (F sym)) (F (G sym)) (S (G (G sym))) (G (G sym))) p s

@[omega_quote] theorem qcat (a b : PR 1) (u : M) :
    at1 (cat a b) u = cat (at1 a u) (at1 b u) := by simp only [cat,spineAt,omega_quote]
@[omega_quote] theorem qcountAt (a b : PR 1) (u : M) :
    at1 (countAt a b) u = countAt (at1 a u) (at1 b u) := by simp only [countAt,spineAt,omega_quote]

theorem catNil (x : M) : cat Z x = x := by rw [cat,spineNil];simp only [omega_quote]
theorem catCons (h p x : M) : cat (consN h p) x = consN h (cat p x) := by
  rw [cat,spineCons];simp only [omega_quote,fstPair,sndPair,cat]
theorem countNil (s : M) : countAt Z s = Z := by rw [countAt,spineNil];simp only [omega_quote]
theorem countCons (h p s : M) : countAt (consN h p) s =
    eqv (F h) s (S (countAt p s)) (countAt p s) := by
  rw [countAt,spineCons];simp only [omega_quote,fstPair,sndPair,countAt]

theorem catMap (f : PR 2) (p u x : M) :
    at2 (Pool.mapped f) u (cat p x) =
      cat (at2 (Pool.mapped f) u p) (at2 (Pool.mapped f) u x) := by
  have g := byList (fun p e =>
      at2 (Pool.mapped f) (F e) (cat p (G e)) =
      cat (at2 (Pool.mapped f) (F e) p) (at2 (Pool.mapped f) (F e) (G e)))
    (by unfold cat spineAt;cert_matrix) (fun _ e => e) Num.arg.snd
    (by intro e;rw [catNil,mapNil,catNil])
    (by intro h p e ih;rw [catCons,mapCons,mapCons,catCons,ih]) p (pairN u x)
  simpa only [fstPair,sndPair] using g

theorem catNs (p u x : M) : ns u (cat p x) = cat (ns u p) (ns u x) := catMap cvN ..
theorem catXs (p u x : M) : xs u (cat p x) = cat (xs u p) (xs u x) := catMap cvX ..
theorem countXs (p u s : M) : countAt (xs u p) s = countAt p s := by
  have g := byList (fun p e => countAt (xs (F e) p) (G e) = countAt p (G e))
    (by unfold countAt spineAt xs;cert_matrix) (fun _ e => e) Num.arg.snd
    (by intro e;rw [xsNil])
    (by intro h p e ih;rw [xsCons,countCons,countCons,onAge,ih]) p (pairN u s)
  simpa only [fstPair,sndPair] using g

#print axioms spineCons
#print axioms catMap
#print axioms countXs
end Aperture.PRA.Finite.View
