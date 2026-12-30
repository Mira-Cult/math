import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceStableUnder

/-! Numerical specialization passes the newest number through the two
    extra lambdas. Its de Bruijn index and the numerical witness are 2. -/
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


def nSpecial (a : M) := callAt fresh (last (arrow (numeral (variableN Z)) (three a))) (third (numeral fresh))
def nBox (a : M) := quant Z (under a)
def nBody (a : M) := callBack (nBox a) a (third (double (wk (nBox a)))) (nSpecial a)
def nCtx (g a : M) := moreN (plus g (double (quant Z a)))
def nCert (a u : M) := lamAt (double (quant Z a)) (introA PA.Num (appAt u (nBody (under a))))

theorem nClean (ok : Clean g) (m : Good (quant Z a)) : Clean (nCtx g a) :=
  (ok.next m.double.weaker).next (Good.numeral (PA.normalVar Z))

theorem freshNum (D : M) : Numeric (consN O (consN O (consN O D))) fresh := PA.nv2 _

theorem openTop : opened (numeral (variableN (Z:M))) fresh = numeral fresh := by
  have e : machine.plug (variableN Z) Z (fresh:M) = fresh := freshOpen (PA.normalVar _)
  rw [opened,plugNumeral,e]

theorem nRead (r : machine.normal a) :
    Proves B v d (consN O (consN O (consN O D)))
      (plus (plus (moreN g) (neg a)) (wk (nBox a))) (nSpecial a)
      (feedN (varN Z) (varN (lit 2))) (twice a) := by
  have A : twice (nBox a) = arrow (numeral (variableN Z)) (three a) := by
    rw [twice,nBox,underQuant,underQuant,quantZero];rfl
  have C : twice (PA.Num:M) = numeral fresh := by
    rw [twice,PA.Num,wkNumeral,wkNumeral,wkVar,wkVar];rfl
  have f := lastAs (B:=B) (v:=v) (d:=d) (D:=consN O (consN O (consN O D)))
    (weak (plus (moreN g) (neg a))) A
  have h := thirdAs (B:=B) (v:=v) (d:=d) (D:=consN O (consN O (consN O D)))
    (weak g) (wk (neg a)) (wk (wk (nBox a))) C
  have u : Proves B v d (consN O (consN O (consN O D)))
      (plus (plus (moreN g) (neg a)) (wk (nBox a))) (third (numeral fresh))
      (varN (lit 2)) (opened (numeral (variableN Z)) fresh) := by
    rw [openTop];exact h
  have o := Proves.apply (a:=numeral (variableN Z)) (b:=three a) f u (freshNum D)
  rw [reopen r] at o
  exact o

theorem nCall (k : Room (quant Z a) d) (h : valid a) :
    Proves B v d (consN O D) (nCtx g a) (nBody (under a))
      (bindN (feedN (varN (lit 2))
        (bindN (feedN (varN O) (feedN (varN Z) (varN (lit 2)))))))
      (double (under a)) := by
  have e : twice (wk (double (quant Z a))) = double (wk (nBox (under a))) := by
    rw [twice,wkDouble,wkDouble,wkDouble,underQuant,underQuant];rfl
  have p : Room (nBox (under a)) d := by
    unfold nBox Room
    rw [hQuant,hUnder (vUnder h),hUnder h,←hQuant];exact k
  exact callBackT (numN _) (vQuant _ (vUnder (vUnder h))) (vUnder h) p
    (k.body.under h) (thirdAs _ _ _ e) (nRead (nUnder a))

theorem numberT (n : Neat g) (r : valid a) (k : Room (quant Z a) d)
    (st : Proves B v d (consN O (consN O D)) (nCtx g a) w p
      (arr (double (under a)) (under a))) :
    Proves B v d D g (nCert a w) (stabArr p)
      (arr (double (quant Z a)) (quant Z a)) := by
  have m := vQuant Z r
  have y : height (quant Z (under a)) ≤ₚ d := by rw [← underQuant,hWk m];exact k.plain
  apply Proves.lam (a:=double (quant Z a)) (b:=quant Z a) _ n (vDouble m) m (k.full m)
  rw [underQuant]
  exact nIntro (plusNeat ..) (vUnder r) y (st.app (nCall k r) (nDouble (nUnder a)) (nUnder a))

declare_model_quote qnSpecial for nSpecial [a] at z
declare_model_quote qnBox for nBox [a] at z
declare_model_quote qnBody for nBody [a] at z
declare_model_quote qnCtx for nCtx [a, b] at z
declare_model_quote qnCert for nCert [a, b] at z

#print axioms numberT
end Stable
end Aperture.PRA.Finite.Expr.Plain
