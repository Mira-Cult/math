import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaSymM
import OriginalSeedRecoder.Transport.SourceAtomChangeCore
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot nIntro moreN numN)
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D s h e g a b x y p q u w t c xs ys n : M}


variable {z f : M}
open PointChange

def chBinder (g s x y z f : M) :=
  introU (lamAt (lhs s y)
    (appAt (cp (mat s x z))
      (transCert (inner g s x y z) s (rise (over (S s) x)) (rise (over (S s) y))
        (rise View.fresh) (fetchAt (inner g s x y z) f) (prev (wk (wk (lhs s y)))))))

def changePointCert (g s x y z f w : M) := appAt (lamAt (mem (S s) x z)
  (chBinder (weak g) s (rise x) (rise y) (rise z) f)) w

declare_model_quote qchBinder for chBinder [a, b, c, d, e, f] at z
declare_model_quote qchangePointCert for changePointCert [a, b, c, d, e, f, g] at z

theorem chBinderT (ok : Clean (outer g s x z)) (m : eH (S s) ⊕ₚ lit 12 ≤ₚ d)
    (b : Var (outer g s x z) f (equal (S s) x y)) :
    Proves nativeB v d D (outer g s x z) (chBinder g s x y z f)
      (bindN (bindN (feedN (replayN (varN O))
        (transN s (useN (S (S (width g))) f) (varN O)))))
      (mem (S s) y z) := by
  have k : eH (S s) ⊕ₚ O ≤ₚ d :=
    leTrans (leAddLeft _ (Exec.ltLit (show 0 < 12 by decide))) m
  have o := ok.weaker.raised
  have h : Clean (inner g s x y z) := o.next (GoodL _ y).weaker
  have u := transT (v:=v) (D:=consN O (consN Z D)) h k
    (normalRise (over (S s) x)) (normalRise (over (S s) y)) (normalRise View.fresh)
    (keepLeft b) (keepRight g s x y z)
  have kx : equal (S s) (rise (over (S s) x)) (rise View.fresh) = wk (lhs s x) :=
    (wkEqual ..).symm
  have len : width (inner g s x y z) = S (S (width g)) := by
    rw [inner,PA.plus,widthCons,weakLength,liftLength,weakLength,outer,widthCons]
  rw [kx,len] at u
  have t := (cpApply m x y z g).app u (machine.normalShift ..) (machine.normalShift ..)
  have e := t.lam (a:=lhs s y) (b:=rhs s z) o.1 (vEqual ..) (vR ..) (hT m y z)
  rw [unpack]
  exact e.bindU ok (vM ..) (hM m y z)

theorem changePointT (ok : Clean g) (m : eH (S s) ⊕ₚ lit 12 ≤ₚ d)
    (nx : machine.normal (G x)) (ny : machine.normal (G y)) (nz : machine.normal (G z))
    (b : Var g f (equal (S s) x y)) (p : Proves nativeB v d D g w u (mem (S s) x z)) :
    Proves nativeB v d D g (changePointCert g s x y z f w)
      (feedN (bindN (bindN (bindN (feedN (replayN (varN O))
        (transN s (useN (S (S (width g))) f) (varN O)))))) u) (mem (S s) y z) := by
  have a : Good (mem (S s) x z) := ⟨nMem _ nx nz,mMem ..⟩
  have t : Good (mem (S s) y z) := ⟨nMem _ ny nz,mMem ..⟩
  have l := ok.next a.weaker
  have h := b.next (wk (mem (S s) x z))
  rw [wkEqual,wkMem] at h
  rw [wkMem] at l
  have q := chBinderT (D:=consN O D) (v:=v) (g:=weak g) (x:=rise x) (y:=rise y) (z:=rise z) l m h
  have r : height (arr (mem (S s) x z) (mem (S s) y z)) ≤ₚ d := by
    rw [hArr (vMem ..) (vMem ..),hMem,hMem,supSame];exact PointChange.cap m
  have br : Proves nativeB v d (consN O D) (plus g (mem (S s) x z))
      (chBinder (weak g) s (rise x) (rise y) (rise z) f)
      (bindN (bindN (feedN (replayN (varN O))
        (transN s (useN (S (S (width g))) f) (varN O)))))
      (wk (mem (S s) y z)) := by
    rw [PA.plus,wkMem,wkMem];rw [weakLength] at q;exact q
  exact (br.lam ok.1 a.validity t.validity r).app p a.1 t.1

#print axioms changePointT
end Aperture.PRA.Finite.Expr.Plain
