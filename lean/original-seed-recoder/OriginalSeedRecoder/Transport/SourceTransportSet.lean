import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceOnPair
import OriginalSeedRecoder.Transport.OmegaSymM

/-! Equality transport at each positive sort. First bind the supplied proof
    and a proof of the converse. Then run the form-indexed traversal using
    the resulting two live ports. Neither proof search nor a truth value
    for the formula occurs in the numerical operation. -/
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


open PA (plus)
variable {v d D g e c s j k n a i z : M}

def swapCert (g e s j k : M) :=
  symCert (plus g (relation e s j k)) s (col (wkScope e) s j) (col (wkScope e) s k)
    (PA.last (wk (relation e s j k)))

def transportSCert (v g e n s j k a i z : M) :=
  appAt (lamAt (relation e s j k)
    (appAt (lamAt (wk (relation e s k j)) (onPair v g e n s j k a z))
      (swapCert g e s j k))) (fetchAt g i)

declare_model_quote qSourceswapCert for swapCert [g, e, s, j, k]
declare_model_quote qTransportSCert for transportSCert [v, g, e, n, s, j, k, a, i, z]

theorem flipT (ok : Clean g) (en : Normal e) (bound : View.eH (S s) ⊕ₚ O ≤ₚ d) :
    Proves nativeB v d (consN O D) (plus g (relation e s j k))
      (swapCert g e s j k) (symN s (varN Z)) (wk (relation e s k j)) := by
  have h : Proves nativeB v d (consN O D) (plus g (relation e s j k))
      (PA.last (wk (relation e s j k))) (varN Z) (relation (wkScope e) s j k) := by
    rw [← relationWk];exact PA.newest _ _
  have eh : Normal (wkScope e) := View.normalScope ..
  rw [relationWk,swapCert]
  exact symmetryT (x:=col (wkScope e) s j) (y:=col (wkScope e) s k)
    (ok.next (relationGood en s j k).weaker) bound (View.nLookup eh ..) (View.nLookup eh ..) h

theorem transportS (ok : Clean g) (en : Normal e) (m : View.eH (S s) ⊕ₚ lit 12 ≤ₚ d)
    (lim : s ≤ₚ v) (n0 : Nums c e D g n) (hc : Checker.ContextOK c)
    (wf : Checker.wfM c a ≠ Z) (can : Checker.normF a = a)
    (h : depth a ⊕ₚ lit 3 ≤ₚ d) (u : Var g i (relation e s j k))
    (f : Var g z (side e s Z j a)) :
    Proves nativeB v d D g (transportSCert v g e n s j k a i z)
      (substN v (S s) a n (width g) i z) (side e s Z k a) := by
  have l := relationGood en s j k
  have r := relationGood en s k j
  have t := sideGood en s Z k a
  have mb : View.eH (S s) ⊕ₚ O ≤ₚ d :=
    leTrans (leAddLeft _ (ltLit (show 0 < 12 by decide))) m
  have hb : depth a ⊕ₚ O ≤ₚ d :=
    leTrans (leAddLeft _ (ltLit (show 0 < 3 by decide))) h
  have b : S (supN (View.eH (S s)) (depth a)) ≤ₚ d := by
    rw [O,addS,addZ] at mb hb
    exact supLt.mpr ⟨mb,hb⟩
  have a1 : height (arr (relation e s j k) (side e s Z k a)) ≤ₚ d := by
    rw [View.hArr l.validity t.validity,relationHeight,sideHeight];exact b
  have a2 : height (arr (wk (relation e s k j)) (wk (side e s Z k a))) ≤ₚ d := by
    rw [View.hArr r.weaker.validity t.weaker.validity,View.hWk r.validity,
      View.hWk t.validity,relationHeight,sideHeight];exact b
  rw [transportSCert,substN,condS,predS]
  refine Pick.aliasT ok l t a1 u.get ?_
  refine Pick.aliasT (ok.next l.weaker) r.weaker t.weaker a2 (flipT ok en mb) ?_
  exact onPairT ok en m lim n0 hc wf can h f

#print axioms transportS
#print axioms qTransportSCert
end Relay
end Aperture.PRA.Finite.Expr.Plain
