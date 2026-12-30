import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceAtomPoint
import OriginalSeedRecoder.Transport.OmegaSymM

/-! The first hit spends the reverse equality under one delayed bind.
    The second hit consumes a forward equality fetched under the first
    certificate's binder. Unselected slots copy the certificate exactly. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss ltLit)
open BoolCode (both either)
namespace Relay
open Checker (bin normT normN normF dataN pairEq FormData formShape termSub)
variable {M : Type} [Ops M] [Model M]
variable {s i j k e d a b x y t c n f r l u w h v D g : M}

def eqFirst (g e s i j k r x y w : M) :=
  cond (chosenN (S s) i x) w
    (transCert g s (col e s k) (col e s j) (pointAt e s i j y) (fetchAt g r) w)
def eqCert (g e s i j k f r _t x y w : M) :=
  let z := eqFirst g e s i j k r x y w
  let a := pointAt e s i k x
  let p := col e s j
  cond (chosenN (S s) i y) z
    (transCert g s a p (col e s k) z (fetchAt (PA.plus g (View.equal (S s) a p)) f))

declare_model_quote qeqFirst for eqFirst [a, b, c, d, e, f, g, h, i, j] at z
declare_model_quote qeqCert for eqCert [a, b, c, d, e, f, g, h, i, j, k, l] at z

theorem eqT (ok : Clean g) (m : View.eH (S s) ⊕ₚ lit 12 ≤ₚ d) (en : View.Normal e)
    (lr : Var g f (relation e s j k)) (rl : Var g r (relation e s k j))
    (wf : Checker.wfM c (bin 1 t (pairN x y)) ≠ Z)
    (src : Proves nativeB v d (cond (chosenN (S s) i x) D (consN O D))
      (cond (chosenN (S s) i x) g (PA.plus g (relation e s k j))) w u
      (cond (chosenN (S s) i x) (side e s i j (bin 1 t (pairN x y)))
        (wk (side e s i j (bin 1 t (pairN x y)))))) :
    Proves nativeB v d D g (eqCert g e s i j k f r t x y w)
      (congrN v s (bin 1 t (pairN x y)) i n f r (width g) u)
      (side e s i k (bin 1 t (pairN x y))) := by
  obtain ⟨⟨_,tx⟩,ty⟩ := (Checker.wfEq ..).mp wf
  have small : View.eH (S s) ⊕ₚ O ≤ₚ d :=
    leTrans (leAddLeft _ (ltLit (show 0 < 12 by decide))) m
  rw [sideEq] at src
  have first : Proves nativeB v d D g (eqFirst g e s i j k r x y w)
      (cond (chosenN (S s) i x) u (transN s (useN (width g) r) u))
      (View.equal t (pointAt e s i k x) (pointAt e s i j y)) := by
    by_cases a : chosenN (S s) i x = Z
    · rw [eqFirst,a,condZ,condZ,neutral a e k j]
      rw [a,condZ,condZ,condZ] at src;exact src
    · have z := (Checker.typeOf tx).symm.trans (touched a e j).1
      rw [eqFirst,condNZ a,condNZ a,z,(touched a e k).2]
      rw [condNZ a,condNZ a,condNZ a,z,(touched a e j).2] at src
      exact transT ok small (colNormal en s k) (colNormal en s j)
        (pointNormal en s i j y) rl.get src
  rw [congrEq,sideEq,eqCert]
  dsimp only
  by_cases a : chosenN (S s) i y = Z
  · rw [a,condZ,condZ,neutral a e k j];exact first
  · have z := (Checker.typeOf ty).symm.trans (touched a e j).1
    rw [condNZ a,condNZ a,z,(touched a e k).2]
    rw [z,(touched a e j).2] at first
    refine transT ok small (pointNormal en s i k x) (colNormal en s j)
      (colNormal en s k) first ?_
    rw [←widthPlus g (View.equal (S s) (pointAt e s i k x) (col e s j))]
    exact (lr.next _).get

#print axioms eqT
end Relay
end Aperture.PRA.Finite.Expr.Plain
