import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PortRefl
import OriginalSeedRecoder.Transport.OmegaSetDefs

/-! Extensionality is identity after interpreting the two bound set variables. In the first-order child no name is inserted. In every positive child the higher sort sought by the two variables differs from the inserted sort. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open View (arr neg quant conj equiv mem fresh over equal eH eqSucc interp tm)
open Checker (bin)
namespace Pairing

theorem viewImp (e a b : M) : interp e (bin 4 a b) = arr (interp e a) (interp e b) := by
  rw [bin,View.interpPair (Exec.ltLit (show 3 < 4 by decide)) (Exec.ltLit (show 4 < 7 by decide)),
    fstPair,sndPair,View.connective,eqvHit _ _ rfl]

theorem viewConj (e a b : M) : interp e (bin 5 a b) = conj (interp e a) (interp e b) := by
  rw [bin,View.interpPair (Exec.ltLit (show 3 < 5 by decide)) (Exec.ltLit (show 5 < 7 by decide)),
    fstPair,sndPair,View.connective,eqvMiss _ _ (ltNe (Exec.ltLit (show 4 < 5 by decide))).symm,
    eqvHit _ _ rfl]

theorem viewBic (e a b : M) :
    interp e (Checker.bic a b) = equiv (interp e a) (interp e b) := by
  rw [Checker.bic,viewConj,viewImp,viewImp];rfl

theorem viewAll (e s a : M) : interp e (bin 7 s a) = quant s (interp (View.enter e s) a) := by
  rw [bin,View.interpQuant (leR _),fstPair,sndPair,View.quantify,eqvHit _ _ rfl]

theorem viewEx (e s a : M) :
    interp e (bin 8 s a) = neg (quant s (neg (interp (View.enter e s) a))) := by
  rw [bin,View.interpQuant (leTrans (leStep _) (leR (lit 8))),fstPair,sndPair,
    View.quantify,eqvMiss _ _ (ltNe (Exec.ltLit (show 7 < 8 by decide))).symm]

theorem viewFresh (e s : M) : tm (View.enter e s) (pairN s Z) = fresh := by
  rcases Checker.peel s with rfl|⟨t,rfl⟩
  · have h : View.num (View.enter e Z) Z = variableN Z := by
      rw [← Checker.zeroPair,View.numVar,Checker.zeroPair,View.enter,View.pushZ,fstPair,View.nthHere]
    rw [View.tmNum,h];rfl
  · rw [View.tmSet,View.enter,View.pushS,sndPair,View.lookupHere];rfl

theorem viewOlder (e s i : M) :
    tm (View.enter e s) (pairN (S s) i) = over s (tm e (pairN (S s) i)) := by
  rw [View.tmSet,View.tmSet,View.enter]
  rcases Checker.peel s with rfl|⟨t,rfl⟩
  · rw [View.pushZ,sndPair,View.wkScope,View.chScope,sndPair,←View.chLookup,
      View.onPt,View.chRaise,over,View.moreZero]
  · rw [View.pushS,sndPair,View.lookupOther (Ne.symm (ltNe (leR (S t)))),
      View.wkScope,View.chScope,sndPair,←View.chLookup,View.onPt,View.chRaise,View.older,
      View.point,View.point,fstPair,sndPair,over,View.moreSucc];rfl

theorem viewMember (e s i : M) :
    interp (View.enter e s) (Checker.membership s i) =
      mem s fresh (over s (tm e (pairN (S s) i))) := by
  rw [Checker.membership,bin,View.interpMem,viewFresh,viewOlder]

theorem viewExt (e s : M) :
    interp e (bin 7 s (Checker.bic (Checker.membership s O) (Checker.membership s Z))) =
      interp e (Checker.equality (S s) (pairN (S s) O) (pairN (S s) Z)) := by
  rw [viewAll,viewBic,viewMember,viewMember,Checker.equality,bin]
  change _ = interp e (pairN O (pairN (S s) _))
  rw [View.interpEq,eqSucc]

#print axioms viewExt
end Pairing

def extBody (e s : M) := interp (View.enter (View.enter e (S s)) (S s))
  (Checker.equality (S s) (pairN (S s) O) (pairN (S s) Z))
def extCert (_g e s : M) := introU (introU (Pairing.idCert (extBody e s)))

theorem extensionView (e s : M) :
    interp e (Checker.extension s) = uni (uni (arr (extBody e s) (extBody e s))) := by
  unfold Checker.extension
  rw [Pairing.viewAll,View.quantSucc,Pairing.viewAll,View.quantSucc,Pairing.viewImp,Pairing.viewExt];rfl

theorem extShape (e s : M) : valid (extBody e s) ∧ height (extBody e s) = eH (S s) := by
  let r := View.enter (View.enter e (S s)) (S s)
  change valid (interp r (pairN O (pairN (S s) _))) ∧ height (interp r (pairN O (pairN (S s) _))) = _
  rw [View.interpEq];exact ⟨View.vEqual ..,View.hEqual ..⟩

theorem extT {B : Backend} {v d D g : M} (ok : Clean g) (e s : M)
    (m : eH (S s) ⊕ₚ lit 3 ≤ₚ d) :
    Proves B v d D g (extCert g e s) extN (interp e (Checker.extension s)) := by
  have u := (extShape e s).1
  have t := View.vArr u u
  have h : height (uni (uni (arr (extBody e s) (extBody e s)))) ≤ₚ d := by
    rw [heightUni,heightUni,View.hArr u u,View.supSame,(extShape e s).2]
    simpa only [lit,addS,addZ] using m
  rw [extensionView]
  refine Proves.bindU ?_ ok (View.vUni t) h
  rw [heightUni] at h
  have k := leTrans (leStep _) h
  refine Proves.bindU ?_ ok.weaker.raised t k
  rw [heightUni] at k
  exact Pairing.identT ok.weaker.raised.weaker.raised u (leTrans (leStep _) k)

declare_model_quote qExtBody for extBody [e, s] unfolding [extBody, Checker.equality, Checker.bin]
declare_model_quote qExtCert for extCert [g, e, s]

#print axioms extT
end Aperture.PRA.Finite.Expr.Plain
