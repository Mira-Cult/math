import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceStableUnder

/-! Positive sorts: lifting the environment increments the physical
    age through a name. Replay removes exactly this gap (not a guessed
    universal eliminator). -/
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


def pSpecial (a : M) := repeatAt (twice a) fresh (last (uni (ageShift O (three a))))
def pBox (a : M) := uni (ageShift O (under a))
def pBody (a : M) := callBack (pBox a) a (prev (double (wk (pBox a)))) (pSpecial a)
def pCtx (g a : M) := lift (weak (plus g (double (uni a))))
def pCert (a u : M) := lamAt (double (uni a)) (introU (appAt u (pBody (under a))))

theorem pTop (m : valid a) : Good (wk (double (uni a))) :=
  ⟨machine.normalShift ..,mobileShift (mDouble ((mobileUni ..).mpr m)) Z O⟩

theorem pClean (ok : Clean g) (m : valid a) : Clean (pCtx g a) :=
  (ok.next (pTop m)).weaker.raised

theorem wkUni (x : M) : wk (uni x) = uni (under x) := shiftUni ..
theorem underAge (h : valid a) : under (ageShift O a) = ageShift O (under a) :=
  ageDeBruijn h ..

theorem pRead (r : machine.normal a) (k : Room a d) (h : valid a) :
    Proves nativeB v d D (plus g (wk (pBox a))) (pSpecial a) (replayN (varN Z)) (twice a) := by
  have m : twice (pBox a) = uni (ageShift O (three a)) := by
    rw [twice,pBox,wkUni,wkUni,underAge (vUnder h),underAge (vUnder (vUnder h))];rfl
  have f := lastAs (B:=nativeB) (v:=v) (d:=d) (D:=D) (weak g) m
  have e : height (three a) ≤ₚ d := by rw [hThree h];exact k.plain
  have o := f.replayOne (PA.normalVar (lit 2)) e (vThree h)
  change Proves _ _ _ _ _ (repeatAt (opened (three a) fresh) fresh _) _ (opened (three a) fresh) at o
  rw [reopen r] at o
  exact o

theorem pCapture (r : valid a) :
    Proves B v d D (plus (pCtx g a) (neg (under a))) (prev (double (wk (pBox (under a)))))
      (varN O) (double (wk (pBox (under a)))) := by
  have z : wk (ageShift Z (wk (wk (double (uni a))))) = double (wk (pBox (under a))) := by
    rw [wkDouble,wkDouble,wkUni,wkUni,ageDouble ((mobileUni ..).mpr (vUnder (vUnder r))),
      ageUni,wkDouble];rfl
  rw [pCtx,PA.plus,PA.plus,weakCons,liftCons]
  exact prevAs _ _ z

theorem pCall (k : Room (uni a) d) (h : valid a) (n : Clean g) :
    Proves nativeB v d (consN Z D) (pCtx g a) (pBody (under a))
      (bindN (feedN (varN O) (bindN (feedN (varN O) (replayN (varN Z))))))
      (double (under a)) := by
  have e := vUnder (vUnder h)
  have b : Room (under a) d :=
    (k.mono (a:=a) (by rw [heightUni];exact leStep _)).under h
  have p : Room (pBox (under a)) d := by
    unfold pBox Room
    rw [heightUni,heightAge e,hUnder (vUnder h),hUnder h,←heightUni];exact k
  exact callBackT (pClean n h).1 (vUni (ageMobile e O)) (vUnder h) p b
    (pCapture h) (pRead (nUnder a) b (vUnder h))

theorem polyT (n : Clean g) (r : valid a) (k : Room (uni a) d)
    (st : Proves nativeB v d (consN Z (consN O D)) (pCtx g a) w p
      (arr (double (under a)) (under a))) :
    Proves nativeB v d D g (pCert a w) (stabPoly p)
      (arr (double (uni a)) (uni a)) := by
  have m := vUni r
  have y : height (uni (under a)) ≤ₚ d := by rw [←wkUni,hWk m];exact k.plain
  apply Proves.lam (a:=double (uni a)) (b:=uni a) _ n.1 (vDouble m) m (k.full m)
  rw [wkUni]
  exact (st.app (pCall k r n) (nDouble (nUnder a)) (nUnder a)).bindU
    (n.next (pTop r)) (vUnder r) y

declare_model_quote qpSpecial for pSpecial [a] at z
declare_model_quote qpBox for pBox [a] at z
declare_model_quote qpBody for pBody [a] at z
declare_model_quote qpCtx for pCtx [a, b] at z
declare_model_quote qpCert for pCert [a, b] at z

#print axioms polyT
end Stable
end Aperture.PRA.Finite.Expr.Plain
