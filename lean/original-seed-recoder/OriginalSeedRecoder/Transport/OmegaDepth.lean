import OriginalSeedRecoder.Transport.OmegaInterp
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

def leafH (t s : M) := cond t Z (eqv t O (eH s) (mH s))
def connH (t x y : M) := eqv t (lit 4) (S (supN x y))
  (eqv t (lit 5) (S (S (supN x (S y)))) (S (supN (S x) (S (S y)))))
def binderH (t s a : M) := eqv t (lit 7) (qH s a) (S (qH s (S a)))

theorem shapeLeaf (t s x y : M) :
    valid (leaf t s x y) ∧ height (leaf t s x y) = leafH t s := by
  rw [leaf,leafH]
  by_cases g : t = Z
  · rw [g,condZ,condZ];exact ⟨vBot,hBot⟩
  rw [condNZ g,condNZ g]
  by_cases k : t = O
  · rw [eqvHit _ _ k,eqvHit _ _ k];exact ⟨vEqual ..,hEqual ..⟩
  · rw [eqvMiss _ _ k,eqvMiss _ _ k];exact ⟨vMem ..,hMem ..⟩

theorem shapePair {x y : M} (t : M) (u : valid x) (v : valid y) :
    valid (connective t x y) ∧ height (connective t x y) = connH t (height x) (height y) := by
  rw [connective,connH]
  by_cases g : t = lit 4
  · rw [eqvHit _ _ g,eqvHit _ _ g];exact ⟨vArr u v,hArr u v⟩
  rw [eqvMiss _ _ g,eqvMiss _ _ g]
  by_cases k : t = lit 5
  · rw [eqvHit _ _ k,eqvHit _ _ k];exact ⟨vConj u v,hConj u v⟩
  · rw [eqvMiss _ _ k,eqvMiss _ _ k];exact ⟨vDisj u v,hDisj u v⟩
theorem shapeQuant {a : M} (t s : M) (u : valid a) :
    valid (quantify t s a) ∧ height (quantify t s a) = binderH t s (height a) := by
  rw [quantify,binderH]
  by_cases g : t = lit 7
  · rw [eqvHit _ _ g,eqvHit _ _ g];exact ⟨vQuant _ u,hQuant ..⟩
  rw [eqvMiss _ _ g,eqvMiss _ _ g,hNeg (vQuant _ (vNeg u)),hQuant,hNeg u]
  exact ⟨vNeg (vQuant _ (vNeg u)),rfl⟩

theorem vInterp (e a : M) : valid (interp e a) := by
  refine Checker.byForm (fun a e => valid (interp e a))
    ⟨mobileN O (interp (G sym) (F sym)),by intro u;simp only [omega_quote,valid,mobile]⟩
    (fun s e => enter e s)
    ⟨enter (G sym) (F (G (F sym))),by intro u;simp only [omega_quote]⟩ ?_ ?_ ?_ ?_ a e
  · intro t d e h;rw [interpLeaf h];exact (shapeLeaf ..).1
  · intro d e h;rw [interpNeg];exact vNeg h
  · intro t d e l h x y;rw [interpPair l h];exact (shapePair _ x y).1
  · intro t d e l h;rw [interpQuant l];exact (shapeQuant _ _ h).1

theorem sameDepth (a x y : M) : height (interp x a) = height (interp y a) := by
  have h := Checker.byForm (fun a e => height (interp (F e) a) = height (interp (G e) a))
    ⟨BoolCode.test (height (interp (F (G sym)) (F sym))) (height (interp (G (G sym)) (F sym))),
      by intro u;simp only [omega_quote,BoolCode.test_iff]⟩
    (fun s e => pairN (enter (F e) s) (enter (G e) s))
    ⟨pairN (enter (F (G sym)) (F (G (F sym)))) (enter (G (G sym)) (F (G (F sym)))),
      by intro u;simp only [omega_quote]⟩
    (by intro t d e h;rw [interpLeaf h,interpLeaf h,(shapeLeaf ..).2,(shapeLeaf ..).2])
    (by intro d e h;rw [interpNeg,interpNeg,hNeg (vInterp ..),hNeg (vInterp ..),h])
    (by intro t d e l h r q
        rw [interpPair l h,interpPair l h,(shapePair _ (vInterp ..) (vInterp ..)).2,
          (shapePair _ (vInterp ..) (vInterp ..)).2,r,q])
    (by intro t d e l h
        rw [fstPair,sndPair] at h
        rw [interpQuant l,interpQuant l,(shapeQuant _ _ (vInterp ..)).2,
          (shapeQuant _ _ (vInterp ..)).2,h]) a (pairN x y)
  simpa only [fstPair,sndPair] using h

theorem hInterp (e a : M) : height (interp e a) = depth a := sameDepth a e Z

theorem depthLeaf {t : M} (h : t <ₚ lit 3) (d : M) :
    depth (pairN t d) = leafH t (F d) := by rw [depth,interpLeaf h,(shapeLeaf ..).2]
theorem depthNeg (d : M) : depth (pairN (lit 3) d) = S (depth d) := by
  rw [depth,interpNeg,hNeg (vInterp ..),hInterp]
theorem depthPair {t : M} (lo : lit 3 <ₚ t) (hi : t <ₚ lit 7) (d : M) :
    depth (pairN t d) = connH t (depth (F d)) (depth (G d)) := by
  rw [depth,interpPair lo hi,(shapePair _ (vInterp ..) (vInterp ..)).2,hInterp,hInterp]
theorem depthQuant {t : M} (h : lit 7 ≤ₚ t) (d : M) :
    depth (pairN t d) = binderH t (F d) (depth (G d)) := by
  rw [depth,interpQuant h,(shapeQuant _ _ (vInterp ..)).2,hInterp]

#print axioms vInterp
#print axioms hInterp
#print axioms depthQuant
end Aperture.PRA.Finite.View
