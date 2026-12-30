import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaSymM
import OriginalSeedRecoder.Transport.OmegaOpenTerm
import OriginalSeedRecoder.Transport.SourceQuantApply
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
open View (Cell alias aliasNormal pt skip wireMem tm)

def atIff (s z x y : M) := equiv (mem s z x) (mem s z y)
def pass (s z : M) := alias s (F z) (G z)

theorem unroll (s t : M) (h : machine.normal (G x)) :
    onPt (plugging Z t) (over (S s) x) = skip Z (S (S s)) x := by
  rw [over,point,View.onPair,View.moreSucc,changePlug,show machine.plug (wk (G x)) Z t = G x from openedWk _ _ h,
       View.skipS,laterZero];rfl

theorem unrollN (t : M) (h : machine.normal (G x)) :
    onPt (plugging Z t) (over Z x) = x := by
  rw [over,point,View.onPair,View.moreZero,changePlug,show machine.plug (wk (G x)) Z t = G x from openedWk _ _ h,
    pair_decode]

theorem openN (h : machine.normal (G x)) (j : machine.normal (G y)) (n : machine.normal a) :
    opened (bound Z x y) a = atIff Z (pt a) x y := by
  simp only [bound,iffT,face,apex,fstPair,sndPair,opened,View.plugEquiv,View.plugMem,View.openPoint n,
    unrollN _ h,unrollN _ j,atIff]

theorem openS (h : machine.normal (G x)) (j : machine.normal (G y))
    (n : machine.normal (G z)) (lim : s ≤ₚ v) :
    View.Span v d (atWN v (S s)) Z
      (opened (bound (S s) x y) (pass s z)) (atIff (S s) z x y) := by
  have h₀ := unroll s (pass s z) h
  have j₀ := unroll s (pass s z) j
  have n₀ := aliasNormal s (F z) n
  have p := View.aliasCell lim Z (F z) n
  rw [addZ,show point (F z) (G z) = z from pair_decode _] at p
  simp only [bound,iffT,face,apex,fstPair,sndPair,opened,View.plugEquiv,View.plugMem,
     View.openPoint (show machine.normal (pass s z) from n₀),h₀,j₀]
  exact (wireMem p (View.blankCell _ _ h)).iffW (wireMem p (View.blankCell _ _ j))


def baseCert (v e g ns s x y a f : M) :=
  cond s (callAt (View.num e (G a)) (fetchAt g f) (numPacket v e g ns (G a)))
    (insertAt (atIff s (tm e a) x y) (pass (P s) (tm e a)) (atWN v s) (fetchAt g f))

theorem atHeight (s z x y : M) :
    height (atIff s z x y) = S (S (S (S (mH s)))) := by
  rw [atIff,hEquiv (View.vMem ..) (View.vMem ..),hMem,hMem,View.supSame]

theorem applyTo (ok : Clean g) (k : room s d) (k6 : lit 6 ≤ₚ d) (lim : s ≤ₚ v)
    (en : View.Normal e) (nx : machine.normal (G x)) (ny : machine.normal (G y))
    (n : Nums c e D g ns) (h₀ : Checker.hasM c s a ≠ Z)
    (can : F a = Z → Checker.normN (G a) = G a)
    (b : Var g f (equal (S s) x y)) :
    Proves nativeB v d D g (baseCert v e g ns s x y a f)
      (applyN v ns (width g) a (useN (width g) f) (atWN v s)) (atIff s (tm e a) x y) := by
  have born := Checker.typeOf h₀
  rw [into] at b
  rcases casesZS s with rfl|⟨s,rfl⟩
  · have wf := (ByEquality.numerical h₀).2
    have nn := n.numeric wf
    have arg : Proves nativeB v d D g (numPacket v e g ns (G a))
        (numberN v ns (width g) (G a)) (opened (View.numeral (variableN Z)) (View.num e (G a))) := by
      rw [numOpen nn.normal];exact numberT ok k6 n wf (can born)
    rw [View.quantZero] at b
    have out := b.get.apply arg nn
    have tx : tm e a = pt (View.num e (G a)) := by
      have t := View.tmNum e (G a)
      rw [←born,pair_decode,born] at t;exact t
    rw [openN nx ny nn.normal] at out
    rw [baseCert,condZ,applyN,born,condZ,tx]
    exact out
  · rw [View.quantSucc] at b
    rw [baseCert,condS,predS,applyN,born,condS]
    refine b.get.wire (View.aliasNormal s _ (View.nTm en a))
      ((openS nx ny (View.nTm en a) (leTrans (leStep _) lim)).finish ?_ ?_)
    · rw [opened,heightPlug (goodB ..).validity,bound,hIff];exact k
    · rw [atHeight];exact k



def pos (s e a x y : M) := neg (arr (mem s (tm e a) x) (mem s (tm e a) y))
def rAt (v e g ns s x y a f : M) :=
  baseCert v (View.wkScope e) (PA.plus g (pos s e a x y)) ns s (shift x) (shift y) a f

theorem shifted (e a x y s : M) :
    wk (atIff s (tm e a) x y) = atIff s (tm (View.wkScope e) a) (shift x) (shift y) := by
  rw [atIff,wkEquiv,wkMem,wkMem,View.wkTm];rfl

theorem shiftedNormal (x : M) : machine.normal (G (shift x)) := by
  rw [shift,onPt,point,sndPair,View.chRaise];exact machine.normalShift ..

theorem applyBelow (ok : Clean g) (k : room s d) (k6 : lit 6 ≤ₚ d) (lim : s ≤ₚ v)
    (n : Nums c e D g ns) (h₀ : Checker.hasM c s a ≠ Z)
    (can : F a = Z → Checker.normN (G a) = G a)
    (b : Var g f (equal (S s) x y)) :
    Proves nativeB v d (consN O D) (PA.plus g (pos s e a x y)) (rAt v e g ns s x y a f)
      (applyN v ns (S (width g)) a (useN (S (width g)) f) (atWN v s)) (wk (atIff s (tm e a) x y)) := by
  let t := pos s e a x y
  have o : Clean (PA.plus g t) :=
    ok.next ⟨machine.normalShift ..,mobileShift (mNeg (mArr (mMem ..) (mMem ..))) ..⟩
  have r := b.next (wk t)
  rw [wkE] at r
  have t' := applyTo o k k6 lim (View.normalScope ..) (shiftedNormal x) (shiftedNormal y)
    (n.step (wk t)) h₀ can r
  rw [widthPlus] at t'
  rw [shifted];exact t'

def coord (e a x : M) := pairN (tm e a) x
theorem coordEq (s e a x : M) : face s (coord e a x) = mem s (tm e a) x := by
  rw [face,coord,fstPair,sndPair]

declare_model_quote qatIff for atIff [a, b, c, d] at v

declare_model_quote qpass for pass [a, b] at v

declare_model_quote qbaseCert for baseCert [a, b, c, d, e, f, g, x, y] at v

declare_model_quote qpos for pos [a, b, c, d, e] at v

declare_model_quote qrAt for rAt [a, b, c, d, e, f, g, x, y] at v

declare_model_quote qcoord for coord [a, b, c] at v


end Pick

def getPointCert (v e g ns s x y a f w : M) :=
  appAt (Pick.takeL s (Pick.coord e a x) (Pick.coord e a y) (Pick.rAt v e g ns s x y a f)) w

theorem getPointT (ok : Clean g) (m : eH (S s) ⊕ₚ lit 12 ≤ₚ d) (lim : s ≤ₚ v)
    (en : View.Normal e) (nx : machine.normal (G x)) (ny : machine.normal (G y))
    (n : Nums c e D g ns) (h₀ : Checker.hasM c s a ≠ Z)
    (can : F a = Z → Checker.normN (G a) = G a)
    (b : Var g f (equal (S s) x y))
    (p : Proves nativeB v d D g w u (mem s (View.tm e a) x)) :
    Proves nativeB v d D g (getPointCert v e g ns s x y a f w)
      (feedN (dirN s O (applyN v ns (S (width g)) a (useN (S (width g)) f) (atWN v s))) u)
      (mem s (View.tm e a) y) := by
  have k₆ : lit 6 ≤ₚ d := leTrans (Printer.leLiteral (show 6 ≤ 12 by decide)) (leTrans (leParts' ..) m)
  have k₀ := leTrans (leParts ..) m
  rw [View.eHSucc] at k₀
  have k : Pick.room s d := leTrans (leStep _) k₀
  have left : Good (mem s (View.tm e a) x) := ⟨View.nMem _ (View.nTm en _) nx,mMem ..⟩
  have right : Good (mem s (View.tm e a) y) := ⟨View.nMem _ (View.nTm en _) ny,mMem ..⟩
  refine Proves.app ?_ p left.1 right.1
  have hx : Good (Pick.face s (Pick.coord e a x)) := by rw [Pick.coordEq];exact left
  have hy : Good (Pick.face s (Pick.coord e a y)) := by rw [Pick.coordEq];exact right
  have slot := Pick.applyBelow ok k k₆ lim n h₀ can b
  have sel := Pick.directionL (v:=v) (D:=D) (w:=Pick.rAt v e g ns s x y a f)
    (p:=applyN v ns (S (width g)) a (useN (S (width g)) f) (atWN v s)) ok k hx hy
  simp only [Pick.path,Pick.iffT,Pick.coordEq] at sel
  exact sel slot

declare_model_quote qgetPointCert for getPointCert [a, b, c, d, e, f, g, x, y, z] at v


#print axioms getPointT
end Aperture.PRA.Finite.Expr.Plain
