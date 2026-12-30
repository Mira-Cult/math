import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourcePortable

/-! Both directions of equality have been made available in absolute
    slots L and L+1. The original argument is retained beneath them.
    Check exactly that bundle at the root of the delayed traversal. -/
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

def two (g e s j k : M) := plus (plus g (relation e s j k)) (wk (relation e s k j))
def onPair (v g e n s j k a z : M) :=
  printed v n (width g) (S (width g)) (order s Z j k)
    (wkScope (wkScope e)) Z (two g e s j k) a z

declare_model_quote qSourcetwo for two [g, e, s, j, k]
declare_model_quote qSourceonPair for onPair [v, g, e, n, s, j, k, a, z]

theorem onPairT {v d D g e c s j k n a z : M}
    (ok : Clean g) (en : Normal e) (m : View.eH (S s) ⊕ₚ lit 12 ≤ₚ d)
    (lim : s ≤ₚ v) (n0 : Nums c e D g n) (hc : Checker.ContextOK c)
    (wf : Checker.wfM c a ≠ Z) (can : Checker.normF a = a)
    (h : depth a ⊕ₚ lit 3 ≤ₚ d) (f : Var g z (side e s Z j a)) :
    Proves nativeB v d (consN O (consN O D)) (two g e s j k)
      (onPair v g e n s j k a z)
      (congrN v s a Z n (width g) (S (width g)) (S (S (width g)))
        (useN (S (S (width g)) ⊕ₚ delayN (S s) Z a) z)) (wk (wk (side e s Z k a))) := by
  let t := two g e s j k
  let g' := plus g (relation e s j k)
  let e' := wkScope (wkScope e)
  let D' := consN O (consN O D)
  have first : Var g' (width g) (wk (relation e s j k)) := by
    simpa only [g',PA.plus,weakLength] using Var.here (weak g) (wk (relation e s j k))
  have l : Var t (width g) (relation e' s j k) := by
    simpa only [t,two,g',PA.plus,e',relationWk] using first.next (wk (wk (relation e s k j)))
  have r : Var t (S (width g)) (relation e' s k j) := by
    have y : Var t (width g') (wk (wk (relation e s k j))) := by
      simpa only [t,two,g',PA.plus,weakLength] using Var.here (weak g') (wk (wk (relation e s k j)))
    simpa only [g',widthPlus,relationWk] using y
  have i : Var t z (side e' s Z j a) := by
    simpa only [t,two,PA.plus,e',sideWk] using (f.next (wk (relation e s j k))).next (wk (wk (relation e s k j)))
  have pass : Enforce v d c n (width g) (S (width g)) (order s Z j k) (zone e' D' t) a := by
    simp only [Enforce,opposed,ports,scope,ghost,zone,A,J,K,order,fstPair,sndPair]
    exact ⟨hc,lim,m,h,wf,can,
      (ok.next (relationGood en s j k).weaker).next (relationGood en s k j).weaker.weaker,
      View.normalScope .., (n0.step _).step _,l,r⟩
  have work := placed pass i
  have hwidth : width t = S (S (width g)) := by unfold t two;rw [widthPlus,widthPlus]
  rw [hwidth] at work
  rw [sideWk,sideWk];exact work

#print axioms onPairT
end Relay
end Aperture.PRA.Finite.Expr.Plain
