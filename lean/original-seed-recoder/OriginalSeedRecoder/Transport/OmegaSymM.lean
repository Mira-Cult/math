import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaJoin
import OriginalSeedRecoder.Transport.SourceInput
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Finite.Printer (varN feedN bindN replayN sealN)
open View (arr neg double conj equiv mem equal quant eH mH hArr hNeg hWk vWk hEquiv hMem
  wkArr wkNeg wkEquiv wkEqual wkMem onPt fresh over point)
open PA (plus last newest prev previous normalBot wkBot)
open Stable (third thirdT)
open Pairing (fork bothCert bothT need quantCert abstractB)
variable {v d D g w p q s x y z a b c t u i e f j ns l r k h : M}

namespace Pick

def apex (s x : M) := pairN fresh (over s x)
def shift (x : M) := onPt (raising Z O) x
def bound (s x y : M) := iffT s (apex s x) (apex s y)
theorem atTop (s x : M) : Good (face s (apex s x)) := by
  rw [face,apex,fstPair,sndPair];exact apartGood ..
theorem goodB (s x y : M) : Good (bound s x y) := (atTop s x).equiv (atTop s y)
theorem into (s x y : M) : equal (S s) x y = quant s (bound s x y) := by
  rw [View.eqSucc,bound,iffT,face,face,apex,apex,fstPair,fstPair,sndPair,sndPair]
theorem wkE (s x y : M) : wk (equal (S s) x y) = equal (S s) (shift x) (shift y) :=
  wkEqual ..
theorem goodE (s x y : M) : Good (equal (S s) x y) := by
  rw [into];exact (goodB ..).quant s

def topCert (s g i a : M) :=
  cond s (callAt (variableN Z) (variableAt (ctxB s g) (S i)) (last (View.numeral (variableN Z))))
    (repeatAt a (variableN Z) (variableAt (ctxB s g) i))
def top (s i : M) := cond s (feedN (varN (S i)) (varN Z)) (replayN (varN i))

theorem topT (u : Good a) (h : height a ≤ₚ d) (r : At i g (quant s a)) :
    Proves nativeB v d (ghostB s D) (ctxB s g) (topCert s g i a) (top s i) a := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · simp only [topCert,top,condZ,ghostB,ctxB]
    have t := slotNext r (View.numeral (variableN Z))
    rw [View.wkQuant,View.quantZero] at t
    have arg := newest (B:=nativeB) (v:=v) (d:=d) (D:=consN O D)
      (View.numeral (variableN Z)) (weak g)
    have ar : Proves nativeB v d (consN O D) (consN (View.numeral (variableN Z)) (weak g))
        (last (View.numeral (variableN Z))) (varN Z)
        (opened (View.numeral (variableN Z)) (variableN Z)) := by
      rw [numOpen (PA.normalVar _)];exact arg
    have k := (atI t).apply ar (numFresh D)
    rw [newestOpen u.1] at k;exact k
  · simp only [topCert,top,condS,ghostB,ctxB]
    have t := inLift (inWeak r)
    rw [View.wkQuant,View.quantSucc,ageUni] at t
    have k := (atI (B:=nativeB) (v:=v) (d:=d) (D:=consN Z D) t).replayOne
      (PA.normalVar Z) (by rw [heightShift u.validity];exact h) (mobileShift u.validity ..)
    rw [newestOpen u.1] at k;exact k


def retract (s x y g : M) :=
  quantCert s <| reverseCert s (apex s x) (apex s y) (topCert s g Z (bound s x y))

theorem retractT (ok : Clean g) (k : eH (S s) ≤ₚ d) (h : At Z g (equal (S s) x y)) :
    Proves nativeB v d D g (retract s x y g) (bindN (feedN (bindN (syN s)) (top s Z)))
      (equal (S s) y x) := by
  have j : height (equal (S s) y x) ≤ₚ d := by rw [View.hEqual];exact k
  rw [into] at j h ⊢
  rw [View.eHSucc] at k
  refine abstractB ok (goodB s y x).validity j ?_
  refine reverseT (ok.enterB s) k (atTop s x) (atTop s y) ?_
  exact topT (goodB ..) (by rw [bound,hIff];exact leTrans (leStep _) k) h

def fuse (s x y z g l : M) :=
  quantCert s <| splice s (apex s x) (apex s y) (apex s z) (topCert s g O (bound s x y))
    (Binder.outputPack s l (bound s y z) g (bound s x y))

theorem fuseT (ok : Clean g) (k : eH (S s) ≤ₚ d)
    (h : At O g (equal (S s) x y)) (r : Var g l (equal (S s) y z)) (L : width g = S l) :
    Proves nativeB v d D g (fuse s x y z g l)
      (bindN (feedN (bindN (feedN (bindN (endN s)) (outUN s))) (top s O))) (equal (S s) x z) := by
  have j : height (equal (S s) x z) ≤ₚ d := by rw [View.hEqual];exact k
  rw [into] at j h r ⊢
  rw [View.eHSucc] at k
  refine abstractB ok (goodB s x z).validity j ?_
  refine spliceT (ok.enterB s) k (atTop s x) (atTop s y) (atTop s z) ?_ ?_
  · exact topT (goodB ..) (by rw [bound,hIff];exact leTrans (leStep _) k) h
  · exact Binder.outputT (goodB s y z) (by rw [bound,hIff];exact leTrans (leStep _) k) r L _

declare_model_quote qapex for apex [a, b] at v

declare_model_quote qshift for shift [a] at v unfolding [shift, raising]

declare_model_quote qbound for bound [a, b, c] at v

declare_model_quote qtopCert for topCert [a, b, c, d] at v

declare_model_quote qretract for retract [a, b, c, d] at v

declare_model_quote qfuse for fuse [a, b, c, d, e, x] at v


end Pick

def symCert (g s x y w : M) :=
  let a := equal (S s) x y
  appAt (lamAt a (Pick.retract s (Pick.shift x) (Pick.shift y) (PA.plus g a))) w

def transCert (g s x y z w r : M) :=
  let a := equal (S s) x y
  let b := equal (S s) y z
  let g₁ := PA.plus g a
  let g₂ := PA.plus g₁ (wk b)
  appAt (lamAt a <| appAt (lamAt (wk b) (Pick.fuse s
    (Pick.shift (Pick.shift x)) (Pick.shift (Pick.shift y)) (Pick.shift (Pick.shift z))
    g₂ (width g₁))) r) w

theorem symmetryT (ok : Clean g) (k : eH (S s) ⊕ₚ O ≤ₚ d)
    (_nx : machine.normal (G x)) (_ny : machine.normal (G y))
    (u : Proves nativeB v d D g w p (equal (S s) x y)) :
    Proves nativeB v d D g (symCert g s x y w) (symN s p) (equal (S s) y x) := by
  rw [O,addS,addZ] at k
  have b : height (arr (equal (S s) x y) (equal (S s) y x)) ≤ₚ d := by
    rw [hArr (View.vEqual ..) (View.vEqual ..),View.hEqual,View.hEqual,View.supSame];exact k
  have j := Pick.goodE s x y
  refine Pick.aliasT ok j (Pick.goodE ..) b u ?_
  have r := slotHere (weak g) (wk (equal (S s) x y))
  have r' : At Z (PA.plus g (equal (S s) x y)) (equal (S s) (Pick.shift x) (Pick.shift y)) := by
    rw [←Pick.wkE];exact r
  have z := Pick.retractT (v:=v) (D:=consN O D) (ok.next j.weaker) (leTrans (leStep _) k) r'
  rw [←Pick.wkE] at z;exact z

theorem transT (ok : Clean g) (k : eH (S s) ⊕ₚ O ≤ₚ d)
    (_nx : machine.normal (G x)) (_ny : machine.normal (G y)) (_nz : machine.normal (G z))
    (u : Proves nativeB v d D g w p (equal (S s) x y))
    (r : Proves nativeB v d (consN O D) (PA.plus g (equal (S s) x y)) t q (wk (equal (S s) y z))) :
    Proves nativeB v d D g (transCert g s x y z w t) (transN s p q) (equal (S s) x z) := by
  rw [O,addS,addZ] at k
  let a := equal (S s) x y
  let b := equal (S s) y z
  let f := equal (S s) x z
  let g₁ := PA.plus g a
  let g₂ := PA.plus g₁ (wk b)
  have e : height (arr a f) ≤ₚ d := by
    rw [show a = equal (S s) x y from rfl,show f = equal (S s) x z from rfl,
      hArr (View.vEqual ..) (View.vEqual ..),View.hEqual,View.hEqual,View.supSame];exact k
  have h : height (arr (wk b) (wk f)) ≤ₚ d := by
    unfold b f
    rw [hArr (vWk (View.vEqual ..)) (vWk (View.vEqual ..)),hWk (View.vEqual ..),hWk (View.vEqual ..),
      View.hEqual,View.hEqual,View.supSame];exact k
  have m : Clean g₁ := ok.next (Pick.goodE s x y).weaker
  have n : Clean g₂ := m.next (Pick.goodE s y z).weaker.weaker
  refine Pick.aliasT ok (Pick.goodE ..) (Pick.goodE ..) e u ?_
  refine Pick.aliasT m (Pick.goodE s y z).weaker (Pick.goodE s x z).weaker h r ?_
  have i : At O g₂ (equal (S s) (Pick.shift (Pick.shift x)) (Pick.shift (Pick.shift y))) := by
    rw [←Pick.wkE,←Pick.wkE]
    exact slotNext (slotHere (weak g) (wk a)) _
  have j : Var g₂ (width g₁) (equal (S s) (Pick.shift (Pick.shift y)) (Pick.shift (Pick.shift z))) := by
    rw [←Pick.wkE,←Pick.wkE,←weakLength g₁]
    exact Var.here ..
  have u' := Pick.fuseT (v:=v) (D:=consN O (consN O D)) n (leTrans (leStep _) k) i j (widthPlus ..)
  rw [←Pick.wkE,←Pick.wkE] at u'
  exact u'

declare_model_quote qsymCert for symCert [a, b, c, d, e] at v

declare_model_quote qtransCert for transCert [a, b, c, d, e, x, y] at v


#print axioms symmetryT
#print axioms transT
end Aperture.PRA.Finite.Expr.Plain
