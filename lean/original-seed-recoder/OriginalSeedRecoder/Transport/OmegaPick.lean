import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PortRefl
import OriginalSeedRecoder.Transport.SourceStableLeaf
import OriginalSeedRecoder.Transport.PortTransOps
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

def sel (a b t u : M) :=
  lamAt (wk a) (lamAt (wk (wk b)) (appAt (third (wk (wk (wk (neg t))))) u))

def tailN (j : M) := bindN (bindN (feedN (varN (lit 2)) (varN j)))

theorem selT (_ok : Clean g) (na : Good a) (nb : Good b)
    (k : height (conj a b) ≤ₚ d)
    (r : Proves nativeB v d (consN O (consN O (consN O D)))
      (plus (plus (plus g (neg t)) (wk a)) (wk (wk b))) u (varN j) (wk (wk (wk t)))) :
    Proves nativeB v d (consN O D) (plus g (neg t)) (sel a b t u) (tailN j)
      (wk (need a b)) := by
  have va := na.validity
  have vb := nb.validity
  have hn := (na.arr nb.neg).validity
  have ht : height (arr (wk a) (neg (wk b))) ≤ₚ d := by
    rw [←wkNeg,←wkArr,hWk hn]
    rw [conj,hNeg hn] at k
    exact leTrans (leStep _) k
  have hu : height (neg (wk (wk b))) ≤ₚ d := by
    rw [←wkNeg,hWk nb.weaker.neg.validity]
    rw [hArr (vWk va) (nb.weaker.neg.validity)] at ht
    exact (supLe.mp (leTrans (leStep _) ht)).2
  rw [need,wkArr,wkNeg]
  refine Proves.lam (a:=wk a) (b:=neg (wk b)) ?_ (PA.plusNeat ..) (vWk va) nb.weaker.neg.validity ht
  rw [wkNeg (wk b)]
  refine Proves.lam (a:=wk (wk b)) (b:=bot) ?_ (PA.plusNeat ..) (vWk (vWk vb)) View.vBot hu
  rw [wkBot]
  have nn := thirdT (B:=nativeB) (v:=v) (d:=d) (D:=consN O (consN O (consN O D)))
    (neg t) (wk a) (wk (wk b)) g
  have same : wk (wk (wk (neg t))) = neg (wk (wk (wk t))) := by simp only [wkNeg]
  have nn' : Proves nativeB v d (consN O (consN O (consN O D)))
      (plus (plus (plus g (neg t)) (wk a)) (wk (wk b)))
      (third (wk (wk (wk (neg t))))) (varN (lit 2)) (neg (wk (wk (wk t)))) := by
    rw [←same];exact nn
  exact nn'.app r (machine.normalShift ..) normalBot


def chooseL (a b u w : M) := appAt u (lamAt (neg a)
  (appAt w (sel a b a (prev (wk (wk (wk a)))))))
def chooseR (a b u w : M) := appAt u (lamAt (neg b)
  (appAt w (sel a b b (last (wk (wk (wk b)))))))

theorem chooseT (ok : Clean g) (na : Good a) (nb : Good b) (nt : Good t)
    (k : height (conj a b) ≤ₚ d) (m : height (double t) ≤ₚ d)
    (st : Proves nativeB v d D g u (stabArr (stabMem s)) (arr (double t) t))
    (o : Proves nativeB v d (consN O D) (plus g (neg t)) w p (wk (conj a b)))
    (r : Proves nativeB v d (consN O (consN O (consN O D)))
      (plus (plus (plus g (neg t)) (wk a)) (wk (wk b))) f (varN j) (wk (wk (wk t)))) :
    Proves nativeB v d D g (appAt u (lamAt (neg t) (appAt w (sel a b t f)))) (dirN s j p) t := by
  apply Proves.app st _ nt.double.1 nt.1
  refine Proves.lam (a:=neg t) (b:=bot) ?_ ok.1 nt.neg.validity View.vBot m
  rw [wkBot]
  rw [conj,wkNeg] at o
  exact o.app (selT ok na nb k r) (machine.normalShift ..) normalBot

theorem chooseLT (ok : Clean g) (na : Good a) (nb : Good b)
    (k : height (conj a b) ≤ₚ d) (m : height (double a) ≤ₚ d)
    (st : Proves nativeB v d D g u (stabArr (stabMem s)) (arr (double a) a))
    (o : Proves nativeB v d (consN O D) (plus g (neg a)) w p (wk (conj a b))) :
    Proves nativeB v d D g (chooseL a b u w) (dirN s O p) a :=
  chooseT ok na nb na k m st o (previous ..)

theorem chooseRT (ok : Clean g) (na : Good a) (nb : Good b)
    (k : height (conj a b) ≤ₚ d) (m : height (double b) ≤ₚ d)
    (st : Proves nativeB v d D g u (stabArr (stabMem s)) (arr (double b) b))
    (o : Proves nativeB v d (consN O D) (plus g (neg b)) w p (wk (conj a b))) :
    Proves nativeB v d D g (chooseR a b u w) (dirN s Z p) b :=
  chooseT ok na nb nb k m st o (newest ..)

theorem aliasT (ok : Clean g) (na : Good a) (nb : Good b)
    (k : height (arr a b) ≤ₚ d) (arg : Proves nativeB v d D g u p a)
    (body : Proves nativeB v d (consN O D) (plus g a) w q (wk b)) :
    Proves nativeB v d D g (appAt (lamAt a w) u) (feedN (bindN q) p) b :=
  (body.lam ok.1 na.validity nb.validity k).app arg na.1 nb.1


declare_model_quote qsel for sel [a, b, c, d] at v

declare_model_quote qchooseL for chooseL [a, b, c, d] at v

declare_model_quote qchooseR for chooseR [a, b, c, d] at v


def face (s x : M) := mem s (F x) (G x)
def higher (x : M) := pairN (onPt (raising Z O) (F x)) (onPt (raising Z O) (G x))
def path (s x y : M) := arr (face s x) (face s y)
def iffT (s x y : M) := equiv (face s x) (face s y)
def room (s d : M) := S (S (S (S (mH s)))) ≤ₚ d

theorem wkFace (s x : M) : wk (face s x) = face s (higher x) := by
  rw [face,wkMem,face,higher,fstPair,sndPair]
theorem wkPath (s x y : M) : wk (path s x y) = path s (higher x) (higher y) := by
  rw [path,wkArr,wkFace,wkFace];rfl
theorem wkIff (s x y : M) : wk (iffT s x y) = iffT s (higher x) (higher y) := by
  rw [iffT,wkEquiv,wkFace,wkFace];rfl
theorem up (s x : M) : Good (face s (higher x)) := by
  rw [←wkFace]
  exact ⟨machine.normalShift ..,mobileShift (mMem ..) ..⟩
theorem hPath (s x y : M) : height (path s x y) = S (mH s) := by
  rw [path,face,face,hArr (View.vMem ..) (View.vMem ..),hMem,hMem,View.supSame]
theorem hIff (s x y : M) : height (iffT s x y) = S (S (S (S (mH s)))) := by
  rw [iffT,face,face,hEquiv (View.vMem ..) (View.vMem ..),hMem,hMem,View.supSame]
theorem vPath (s x y : M) : valid (path s x y) := View.vArr (View.vMem ..) (View.vMem ..)
theorem room.iffW (k : room s d) (x y : M) : height (iffT s x y) ≤ₚ d := by rw [hIff];exact k
theorem room.stab (k : room s d) (x y : M) : Stable.Room (path s x y) d := by
  rw [Stable.Room,hPath];exact k

def stability (s x y : M) := Stable.arrCert (face s x) (face s y)
  (Stable.memCert s (F (higher (higher y))) (G (higher (higher y))))

theorem stabilityT (ok : Clean g) (k : room s d) (nx : Good (face s x)) (ny : Good (face s y)) :
    Proves nativeB v d D g (stability s x y) (stabArr (stabMem s))
      (arr (double (path s x y)) (path s x y)) := by
  refine Stable.arrowT ok.1 nx.validity ny.validity (k.stab x y) ?_
  have w := ((k.stab x y).right nx.validity ny.validity).twice ny.validity
  rw [Stable.twice,wkFace,wkFace] at w ⊢
  exact Stable.memT (Stable.cleanTwo ok nx ny) w
declare_model_quote qface for face [a, b] at v

declare_model_quote qhigher for higher [a] at v unfolding [higher, raising]

declare_model_quote qpath for path [a, b, c] at v

declare_model_quote qiffT for iffT [a, b, c] at v

declare_model_quote qstability for stability [a, b, c] at v



def takeL (s x y w : M) := chooseL (path s x y) (path s y x) (stability s x y) w
def takeR (s x y w : M) := chooseR (path s x y) (path s y x) (stability s y x) w

theorem directionL (ok : Clean g) (k : room s d) (nx : Good (face s x)) (ny : Good (face s y))
    (o : Proves nativeB v d (consN O D) (plus g (neg (path s x y))) w p (wk (iffT s x y))) :
    Proves nativeB v d D g (takeL s x y w) (dirN s O p) (path s x y) := by
  have h : height (double (path s x y)) ≤ₚ d := by
    rw [View.hDouble (vPath ..)];exact (k.stab x y).sec
  exact chooseLT ok (nx.arr ny) (ny.arr nx) (k.iffW x y) h (stabilityT ok k nx ny) o

theorem directionR (ok : Clean g) (k : room s d) (nx : Good (face s x)) (ny : Good (face s y))
    (o : Proves nativeB v d (consN O D) (plus g (neg (path s y x))) w p (wk (iffT s x y))) :
    Proves nativeB v d D g (takeR s x y w) (dirN s Z p) (path s y x) := by
  have h : height (double (path s y x)) ≤ₚ d := by
    rw [View.hDouble (vPath ..)];exact (k.stab y x).sec
  exact chooseRT ok (nx.arr ny) (ny.arr nx) (k.iffW x y) h (stabilityT ok k ny nx) o

declare_model_quote qtakeL for takeL [a, b, c, d] at v

declare_model_quote qtakeR for takeR [a, b, c, d] at v


end Pick

#print axioms Pick.directionL
#print axioms Pick.directionR
end Aperture.PRA.Finite.Expr.Plain
