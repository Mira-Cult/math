import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceAtomPoint
import OriginalSeedRecoder.Transport.OmegaPointM
import OriginalSeedRecoder.Transport.SourceAtomChange

/-! The membership argument can hit either side, never both: their
    sorts are successive. The higher hit uses the same actual argument;
    its numerical normality comes from the parent proof recognizer. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss ltLit)
open BoolCode (both either)
namespace Relay
open Checker (bin normT normN normF dataN pairEq FormData formShape termSub)
variable {M : Type} [Ops M] [Model M]
variable {s i j k e d a b x y t c n f r l u w h v D g : M}

def memCert (v g e ns s i j k f _r t x y w : M) :=
  cond (chosenN (S s) i y)
    (cond (chosenN (S s) i x) w
      (changePointCert g s (col e s j) (col e s k) (pointAt e s i j y) f w))
    (getPointCert v e g ns t (col e s j) (col e s k) x f w)

declare_model_quote qmemCert for memCert [a, b, c, d, e, f, g, h, i, j, k, l, m, n] at z

theorem memT (ok : Clean g) (m : View.eH (S s) ⊕ₚ lit 12 ≤ₚ d) (en : View.Normal e)
    (lr : Var g f (relation e s j k)) (_rl : Var g r (relation e s k j))
    (wf : Checker.wfM c (bin 2 t (pairN x y)) ≠ Z) (lim : s ≤ₚ v)
    (can : normF (bin 2 t (pairN x y)) = bin 2 t (pairN x y)) (nums : Nums c e D g n)
    (src : Proves nativeB v d D g w u (side e s i j (bin 2 t (pairN x y)))) :
    Proves nativeB v d D g (memCert v g e n s i j k f r t x y w)
      (congrN v s (bin 2 t (pairN x y)) i n f r (width g) u)
      (side e s i k (bin 2 t (pairN x y))) := by
  obtain ⟨⟨_,tx⟩,ty⟩ := (Checker.wfMem ..).mp wf
  rw [sideMem] at src
  rw [congrMem,sideMem,memCert]
  dsimp only
  by_cases a : chosenN (S s) i y = Z
  · rw [a,condZ,condZ,neutral a e k j]
    by_cases b : chosenN (S s) i x = Z
    · rw [b,condZ,condZ,neutral b e k j];exact src
    · have z := (Checker.typeOf tx).symm.trans (touched b e j).1
      rw [condNZ b,condNZ b,z,(touched b e k).2]
      rw [z,(touched b e j).2] at src
      exact changePointT ok m (colNormal en s j) (colNormal en s k)
        (pointNormal en s i j y) lr src
  · have z := (Checker.typeOf ty).symm.trans (touched a e j).1
    have h : t = s := by simpa only [predS] using congrArg P z
    subst t
    have miss : F x ≠ S s := by
      rw [Checker.typeOf tx];exact ltNe (leR _)
    rw [condNZ a,condNZ a,(touched a e k).2,other miss]
    rw [(touched a e j).2,other miss] at src
    exact getPointT ok m lim en (colNormal en s j) (colNormal en s k) nums tx
      (normMem can) lr src

#print axioms memT
end Relay
end Aperture.PRA.Finite.Expr.Plain
