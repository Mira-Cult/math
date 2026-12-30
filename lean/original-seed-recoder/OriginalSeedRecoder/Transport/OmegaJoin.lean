import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaPick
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

def once (x : M) := higher (higher x)
def twice (x : M) := once (once x)

def reverseCert (s x y w : M) :=
  let a := iffT s x y
  let r := third (wk (wk (wk a)))
  appAt (lamAt a <| bothCert (path s (higher y) (higher x)) (path s (higher x) (higher y))
    (takeR s (once x) (once y) r) (takeL s (once x) (once y) r)) w

theorem reverseT (ok : Clean g) (k : S (S (S (S (S (mH s))))) ≤ₚ d)
    (nx : Good (face s x)) (ny : Good (face s y))
    (p₀ : Proves nativeB v d D g w p (iffT s x y)) :
    Proves nativeB v d D g (reverseCert s x y w) (feedN (bindN (syN s)) p) (iffT s y x) := by
  have k' : room s d := leTrans (leStep _) k
  have m : height (arr (iffT s x y) (iffT s y x)) ≤ₚ d := by
    rw [hArr (show valid (iffT s x y) from (nx.equiv ny).validity) (show valid (iffT s y x) from (ny.equiv nx).validity),hIff,hIff,View.supSame];exact k
  have o := ok.next (nx.equiv ny).weaker
  have l := (up s y).arr (up s x)
  have r := (up s x).arr (up s y)
  have b := Pairing.forkClean o l r
  refine aliasT ok (nx.equiv ny) (ny.equiv nx) m p₀ ?_
  rw [wkIff s y x]
  refine bothT (a:=path s (higher y) (higher x)) (b:=path s (higher x) (higher y)) o l r (k'.iffW (higher y) (higher x)) ?_ ?_
  · rw [wkPath]
    refine directionR b k' (up ..) (up ..) ?_
    rw [once,once,←wkIff,←wkIff]
    exact thirdT ..
  · rw [wkPath]
    refine directionL b k' (up ..) (up ..) ?_
    rw [once,once,←wkIff,←wkIff]
    exact thirdT ..


def nthBox (i t : M) := box t (varN i) (varCert i)
theorem fourthT (a b c t g : M) :
    Proves nativeB v d D (plus (plus (plus (plus g a) b) c) t)
      (nthBox (lit 3) (wk (wk (wk (wk a))))) (varN (lit 3)) (wk (wk (wk (wk a)))) := by
  simp only [PA.plus,weakCons,nthBox,boxIff]
  refine ⟨True.intro,True.intro,Plain.here ?_⟩
  simp only [At,inBounds,widthCons,lit,slotS,slotZ]
  exact ⟨leSucc (leSucc (leSucc (leSucc (leZ _)))),True.intro⟩

theorem fifthT (a b c t e g : M) :
    Proves nativeB v d D (plus (plus (plus (plus (plus g a) b) c) t) e)
      (nthBox (lit 4) (wk (wk (wk (wk (wk a)))))) (varN (lit 4)) (wk (wk (wk (wk (wk a))))) := by
  simp only [PA.plus,weakCons,nthBox,boxIff]
  refine ⟨True.intro,True.intro,Plain.here ?_⟩
  simp only [At,inBounds,widthCons,lit,slotS,slotZ]
  exact ⟨leSucc (leSucc (leSucc (leSucc (leSucc (leZ _))))),True.intro⟩

def pipe (s x u w : M) :=
  lamAt (face s x) (appAt w (appAt u (last (wk (face s x)))))

theorem pipeT (ok : Clean g) (k : room s d) (nx : Good (face s x))
    (a₀ : Proves nativeB v d (consN O D) (plus g (face s x)) u p (path s (higher x) (higher y)))
    (b₀ : Proves nativeB v d (consN O D) (plus g (face s x)) w q (path s (higher y) (higher z))) :
    Proves nativeB v d D g (pipe s x u w) (bindN (feedN q (feedN p (varN Z)))) (path s x z) := by
  have m : height (path s x z) ≤ₚ d := (k.stab x z).plain
  refine Proves.lam (a:=face s x) (b:=face s z) ?_ ok.1 nx.validity (View.vMem ..) m
  rw [wkFace s z]
  apply Proves.app b₀ _ (up ..).1 (up ..).1
  apply Proves.app a₀ _ (up ..).1 (up ..).1
  rw [←wkFace];exact newest ..

declare_model_quote qonce for once [a] at v

declare_model_quote qtwice for twice [a] at v

declare_model_quote qpipe for pipe [a, b, c, d] at v

declare_model_quote qnthBox for nthBox [a, b] at v

declare_model_quote qreverseCert for reverseCert [a, b, c, d] at v



def compose (s x y z : M) :=
  let u := iffT s x y
  let w := iffT s y z
  let l := nthBox (lit 4) (wk (wk (wk (wk (wk u)))))
  let r := nthBox (lit 3) (wk (wk (wk (wk (wk w)))))
  bothCert (path s (once x) (once z)) (path s (once z) (once x))
    (pipe s (higher (once x)) (takeL s (twice x) (twice y) l) (takeL s (twice y) (twice z) r))
    (pipe s (higher (once z)) (takeR s (twice y) (twice z) r) (takeR s (twice x) (twice y) l))

theorem composeT (ok : Clean g) (k : room s d) (nx : Good (face s x))
    (ny : Good (face s y)) (nz : Good (face s z)) :
    Proves nativeB v d D (plus (plus g (iffT s x y)) (wk (iffT s y z)))
      (compose s x y z) (endN s) (iffT s (once x) (once z)) := by
  have o := (ok.next (nx.equiv ny).weaker).next (ny.equiv nz).weaker.weaker
  have l := (up s (higher x)).arr (up s (higher z))
  have r := (up s (higher z)).arr (up s (higher x))
  have b := Pairing.forkClean o l r
  refine bothT (a:=path s (once x) (once z)) (b:=path s (once z) (once x)) o l r
    (k.iffW (once x) (once z)) ?_ ?_
  · rw [wkPath]
    have n := up s (once x)
    have e := b.next n.weaker
    refine pipeT (y:=higher (once y)) b k n ?_ ?_
    · refine directionL e k (up ..) (up ..) ?_
      simp only [twice,once,←wkIff]
      exact fifthT ..
    · refine directionL e k (up ..) (up ..) ?_
      simp only [twice,once,←wkIff]
      exact fourthT ..
  · rw [wkPath]
    have n := up s (once z)
    have e := b.next n.weaker
    refine pipeT (y:=higher (once y)) b k n ?_ ?_
    · refine directionR e k (up ..) (up ..) ?_
      simp only [twice,once,←wkIff]
      exact fourthT ..
    · refine directionR e k (up ..) (up ..) ?_
      simp only [twice,once,←wkIff]
      exact fifthT ..



def splice (s x y z u w : M) :=
  appAt (lamAt (iffT s x y) (appAt (lamAt (wk (iffT s y z)) (compose s x y z)) w)) u

theorem vIff (s x y : M) : valid (iffT s x y) := View.vEquiv (View.vMem ..) (View.vMem ..)

theorem spliceT (ok : Clean g) (k : S (S (S (S (S (mH s))))) ≤ₚ d)
    (nx : Good (face s x)) (ny : Good (face s y)) (nz : Good (face s z))
    (l : Proves nativeB v d D g u p (iffT s x y))
    (r : Proves nativeB v d (consN O D) (plus g (iffT s x y)) w q (wk (iffT s y z))) :
    Proves nativeB v d D g (splice s x y z u w)
      (feedN (bindN (feedN (bindN (endN s)) q)) p) (iffT s x z) := by
  have b : height (arr (iffT s x y) (iffT s x z)) ≤ₚ d := by
    rw [hArr (vIff ..) (vIff ..),hIff,hIff,View.supSame];exact k
  have f : height (arr (wk (iffT s y z)) (wk (iffT s x z))) ≤ₚ d := by
    rw [hArr (vWk (vIff ..)) (vWk (vIff ..)),hWk (vIff ..),hWk (vIff ..),hIff,hIff,View.supSame];exact k
  have o := ok.next (nx.equiv ny).weaker
  refine aliasT ok (nx.equiv ny) (nx.equiv nz) b l ?_
  refine aliasT o (ny.equiv nz).weaker (nx.equiv nz).weaker f r ?_
  rw [wkIff s x z,wkIff s (higher x) (higher z)]
  exact composeT (D:=consN O (consN O D)) (v:=v) ok (leTrans (leStep _) k) nx ny nz

declare_model_quote qcompose for compose [a, b, c, d] at v

declare_model_quote qsplice for splice [a, b, c, d, e, x] at v


end Pick
#print axioms Pick.reverseT
#print axioms Pick.spliceT
end Aperture.PRA.Finite.Expr.Plain
