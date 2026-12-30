import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceStableNumber
import OriginalSeedRecoder.Transport.SourceStablePoly

/-! Numerical and name binders have the same outer context extension,
    but exactly one of them lifts the captured physical ages. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
open View
namespace Stable
open PA (plus plusNeat prev previous last newest abstractNeg wkBot normalBot nIntro moreN numN)
variable {M : Type} [Ops M] [Model M]
variable {B : Backend} {v d D s h e g a b x y p q u w t : M}


def qCtx (g s a : M) := cond s (nCtx g a) (pCtx g a)
def qDom (D s : M) := cond s (consN O (consN O D)) (consN Z (consN O D))
def qCert (s a u : M) := cond s (nCert a u) (pCert a u)

theorem quantT (n : Clean g) (r : valid a) (k : Room (quant s a) d)
    (st : Proves nativeB v d (qDom D s) (qCtx g s a) w p
      (arr (double (under a)) (under a))) :
    Proves nativeB v d D g (qCert s a w) (stabAll s p)
      (arr (double (quant s a)) (quant s a)) := by
  rcases casesZS s with rfl | ⟨j,rfl⟩
  · rw [qDom,qCtx,condZ,condZ] at st
    rw [qCert,stabAll,condZ,condZ]
    exact numberT n.1 r k st
  · rw [qDom,qCtx,condS,condS] at st
    rw [quantSucc] at k
    rw [qCert,stabAll,condS,condS,quantSucc]
    exact polyT n r k st

theorem qClean (n : Clean g) (r : Good a) (s : M) : Clean (qCtx g s a) := by
  rcases casesZS s with rfl | ⟨j,rfl⟩
  · rw [qCtx,condZ];exact nClean n (r.quant _)
  · rw [qCtx,condS];exact pClean n r.validity
theorem qNeat (n : Clean g) (r : valid a) (s : M) : Neat (qCtx g s a) := by
  rcases casesZS s with rfl | ⟨j,rfl⟩
  · rw [qCtx,condZ];exact numN _
  · rw [qCtx,condS];exact (pClean n r).1

theorem underNeg (x : M) : under (neg x) = neg (under x) := by
  rw [under,←changeShift,chNeg,changeShift];rfl
theorem underArr (x y : M) : under (arr x y) = arr (under x) (under y) := by
  rw [under,←changeShift,chArr,changeShift,changeShift];rfl

def negBody (s x : M) := qCert s (neg x) (negCert (under x))
theorem quantNegT (n : Clean g) (r : valid a) (k : Room (quant s (neg a)) d) :
    Proves nativeB v d D g (negBody s a) (stabAll s stabNeg)
      (arr (double (quant s (neg a))) (quant s (neg a))) := by
  have m := k.body.under (vNeg r)
  rw [underNeg] at m
  apply quantT n (vNeg r) k
  rw [underNeg]
  exact negT (qNeat n (vNeg r) s) (vUnder r) m

def aNegBody (x y : M) := pCert (arr x (neg y)) (anCert (under x) (under y))
theorem polyArrowNegT (n : Clean g) (u : valid a) (r : valid b) (k : Room (uni (arr a (neg b))) d) :
    Proves nativeB v d D g (aNegBody a b) (stabPoly (stabArr stabNeg))
      (arr (double (uni (arr a (neg b)))) (uni (arr a (neg b)))) := by
  have z := vArr u (vNeg r)
  have l : Room (arr a (neg b)) d := k.mono (by rw [heightUni];exact leStep _)
  have m := l.under z
  rw [underArr,underNeg] at m
  apply polyT n z k
  rw [underArr,underNeg]
  exact arrowNegT (pClean n z).1 (vUnder u) (vUnder r) m

declare_model_quote qqCtx for qCtx [a, b, c] at z
declare_model_quote qqDom for qDom [a, b] at z
declare_model_quote qqCert for qCert [a, b, c] at z
declare_model_quote qnegBody for negBody [a, b] at z
declare_model_quote qaNegBody for aNegBody [a, b] at z

#print axioms quantT
#print axioms quantNegT
#print axioms polyArrowNegT
end Stable
end Aperture.PRA.Finite.Expr.Plain
