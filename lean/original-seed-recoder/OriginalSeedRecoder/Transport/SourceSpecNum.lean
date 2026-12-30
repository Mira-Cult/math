import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceStable
import OriginalSeedRecoder.Transport.PortPairs
import OriginalSeedRecoder.Transport.OmegaSetDefs
import OriginalSeedRecoder.Transport.SourceTransportQuote

/-! Numerical specialization in the comprehension printer.  The `+7` is
    `+2` for the double negation, `+4` for the equivalence, and one binder. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
namespace SpecNum
open Pairing
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot nIntro moreN numN)
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D s h e g a b x y p q u w t : M}


def etaBody (a : M) := appAt (last (wk (neg (wk a)))) (prev (wk (wk a)))
def etaCert (a : M) := lamAt a (lamAt (neg (wk a)) (etaBody a))
def etaCode : M := bindN (bindN (feedN (varN Z) (varN O)))

theorem etaArrow (ok : Clean g) (u : valid a) (r : Stable.Room a d) :
    Proves B v d D g (etaCert a) etaCode (arr a (double a)) := by
  have k : height (arr a (double a)) ≤ₚ d := by
    rw [hArr u (vDouble u),hDouble u,supRight (leTrans (leStep _) (leStep _))]
    exact r
  refine Proves.lam (a:=a) (b:=double a) ?_ ok.1 u (vDouble u) k
  rw [wkDouble]
  have b : height (double (wk a)) ≤ₚ d := by
    rw [hDouble (vWk u),hWk u];exact r.sec
  refine abstractNeg ?_ (plusNeat ..) (vNeg (vWk u)) b
  exact (Stable.topNeg (wk a) _).app (previous ..) (machine.normalShift ..) normalBot

def halfCert (v g e x : M) :=
  let a := interp e x
  bothCert (arr (double a) a) (arr a (double a))
    (stabCert v (Pairing.fork g (arr (double a) a) (arr a (double a))) (wkScope e) x)
    (etaCert (wk a))

theorem eqBound (u : valid a) :
    height (equiv (double a) a) = height a ⊕ₚ lit 6 := by
  rw [hEquiv (vDouble u) u, hDouble u, supLeft (leTrans (leStep _) (leStep _))]
  simp only [lit,addS,addZ]

theorem core (ok : Clean g) (n : View.Normal e) (r : depth x ⊕ₚ lit 6 ≤ₚ d) :
    Proves nativeB v d D g (halfCert v g e x) (bothN (G (descN x)) etaCode)
      (equiv (double (interp e x)) (interp e x)) := by
  have u := interpGood n x
  have w := Pairing.forkClean ok (u.double.arr u) (u.arr u.double)
  have m : height (equiv (double (interp e x)) (interp e x)) ≤ₚ d := by
    rw [eqBound u.validity,hInterp];exact r
  apply Pairing.bothT ok (u.double.arr u) (u.arr u.double) m
  · rw [wkArr,wkDouble,wkInterp]
    exact stableT w (normalScope ..) r
  · rw [wkArr,wkDouble]
    apply etaArrow w u.weaker.validity
    apply Stable.Room.fromAdd
    rw [hWk u.validity,hInterp];exact r

theorem bound (m : depth x ⊕ₚ lit 7 ≤ₚ d) :
    height (quant Z (equiv (double (interp e x)) (interp e x))) ≤ₚ d := by
  rw [hQuant,eqBound (vInterp ..),hInterp,qH,condZ]
  rw [supRight]
  · exact (show S (depth x ⊕ₚ lit 6) = depth x ⊕ₚ lit 7 from (addS ..).symm) ▸ m
  · exact leTrans (Exec.ltLit (show 2 < 6 by decide)) (leParts' ..)

declare_model_quote qetaBody for etaBody [a] at z
declare_model_quote qetaCert for etaCert [a] at z
declare_model_quote qetaCode for etaCode [] at z
declare_model_quote qhalfCert for halfCert [a, b, c, d] at z

end SpecNum
variable {M : Type} [Ops M] [Model M]

def specNumCert (v g e a : M) :=
  Pairing.quantCert Z (SpecNum.halfCert v (ctxB Z g) (View.enter e Z) a)
declare_model_quote qspecNumCert for specNumCert [a, b, c, d] at z

theorem specNumT {v d D g e a : M} (ok : Clean g) (m : depth a ⊕ₚ lit 7 ≤ₚ d) :
    Proves nativeB v d D g (specNumCert v g e a) (specNatN a) (specialized e a Z) := by
  rw [specialized,componentZero]
  refine Pairing.abstractB ok (vEquiv (vDouble (vInterp ..)) (vInterp ..))
    (SpecNum.bound m) ?_
  exact SpecNum.core (ok.enterB Z) (normalEnter e Z)
    (leTrans (leAddLeft _ (Exec.ltLit (show 5 < 7 by decide))) m)
#print axioms specNumT
end Aperture.PRA.Finite.Expr.Plain
