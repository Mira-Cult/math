import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceStableNeg

/-! One frame used by arrow, number, and name specialization:
    λk. h (λr. k (atNew r)). No mobility of the caller is needed here. -/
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


def third (a : M) := box a (varN (lit 2)) (varCert (lit 2))
theorem thirdT (a b t g : M) :
    Proves B v d D (plus (plus (plus g a) b) t) (third (wk (wk (wk a))))
      (varN (lit 2)) (wk (wk (wk a))) := by
  rw [PA.plus,PA.plus,PA.plus,weakCons,weakCons,weakCons,third,boxIff]
  refine ⟨rfl,rfl,Plain.here ?_⟩
  rw [At,inBounds,widthCons,widthCons,widthCons]
  change S (S (S Z)) ≤ₚ _ ∧ slot (S (S Z)) _ = _
  rw [slotS,slotS,slotZ]
  exact ⟨leSucc (leSucc (leSucc (leZ _))),rfl⟩

theorem earlierN (a b g : M) :
    Proves B v d D (plus (plus g (neg a)) b) (prev (wk (wk (neg a)))) (varN O)
      (neg (wk (wk a))) := by
  rw [← wkNeg (wk a),← wkNeg a];exact previous ..

theorem earlierD (a b g : M) :
    Proves B v d D (plus (plus g (double a)) b) (prev (wk (wk (double a)))) (varN O)
      (double (wk (wk a))) := by
  rw [← wkDouble (wk a),← wkDouble a];exact previous ..

theorem thirdD (a b t g : M) :
    Proves B v d D (plus (plus (plus g (double a)) b) t) (third (wk (wk (wk (double a)))))
      (varN (lit 2)) (double (wk (wk (wk a)))) := by
  rw [← wkDouble (wk (wk a)),← wkDouble (wk a),← wkDouble a];exact thirdT ..

def callBack (a b f u : M) := lamAt (neg b) <|
  appAt f (lamAt (wk a) (appAt (prev (wk (wk (neg b)))) u))

theorem callBackT {f : M} (n : Neat g) (ha : valid a) (hb : valid b)
    (ka : Room a d) (kb : Room b d)
    (z : Proves B v d (consN O D) (plus g (neg b)) f p (double (wk a)))
    (r : Proves B v d (consN O (consN O D)) (plus (plus g (neg b)) (wk a)) u q (wk (wk b))) :
    Proves B v d D g (callBack a b f u)
      (bindN (feedN p (bindN (feedN (varN O) q)))) (double b) := by
  have l : height (neg (wk a)) ≤ₚ d := by rw [hNeg (vWk ha),hWk ha];exact ka.first
  have o : height (double b) ≤ₚ d := by rw [hDouble hb];exact kb.sec
  apply abstractNeg _ n (vNeg hb) o
  apply Proves.app z _ (nNeg (machine.normalShift ..)) normalBot
  exact abstractNeg ((earlierN ..).app r (machine.normalShift ..) normalBot) (plusNeat ..)
    (vWk ha) l

declare_model_quote qthird for third [a] at z
declare_model_quote qcallBack for callBack [a, b, c, d] at z

#print axioms callBackT
end Stable
end Aperture.PRA.Finite.Expr.Plain
