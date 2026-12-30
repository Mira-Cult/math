import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroCall
import OriginalSeedRecoder.Transport.ZeroOpen
import OriginalSeedRecoder.Transport.ZeroWire

/-! Dispatch the current paired value through the current pair of
physical receivers. Only the top frame and the local annotation move;
the tail certificate is unchanged. -/
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvLit put)
open Kont (callCert openingCert)
variable {γ d root x k y j t g u e s p l m c : M}

def resume (d data c o a b i g z s : M) :=
  let h := F data
  let v := F (G data)
  let r := G (G data)
  eqv o (lit 2) (building (opened a i) g (F z) (G z) (callCert a b i (protectedCert d c) s))
    (eqv o (lit 3) (callNext d a b i z c s)
      (eqv o (lit 4) (openNext d a i c s)
        (eqv o (lit 5) (ready (uni a) (protectedCert d c) (openingCert a i s))
          (eqv o (lit 6) (ready b (guardCert h v r b c) s)
            (wireNext d h v r b c s)))))

def readyNext (d k c u : M) :=
  let t := head u
  resume d (G (head k)) c (kOf t) (aOf t) (bOf t) (iOf t) (qOf t) (rOf t) (lo u)


declare_model_quote qZReadyNext for readyNext [a, b, c, d] unfolding [readyNext, resume]


theorem readyAt (d c v a b i g z s e k : M) (n : Nat) :
    readyNext d (put n v k) c (tree (mark (lit n) a b i g z) s e) =
      resume d v c (lit n) a b i g z s := by
  simp only [readyNext,put,headCons,sndPair,fstPair,tagTree,loTree,kOf,aOf,bOf,iOf,qOf,rOf,mark]

theorem onReady (root : M) (v : Holds actual W γ d x y t c)
    (kn : Kont actual runTime γ d k j t s) :
    Adv γ d root x k y j (readyNext d k c s) := by
  cases kn.view with
  | done => exact False.elim (v.nonBot rfl)
  | @second a b i g p l m k j z s e num body env wb next =>
    rw [readyAt]
    simp (config := {decide := true}) only [resume,eqvLit,↓reduceIte]
    have stk := Kont.call (H:=runTime) num v.install next
    exact advances (Exec.continueSecond d γ root x k y j p l (F p) m)
      (Good.build x y root body wb env stk)
  | @call a b i g p q k j z s e num hf next =>
    rw [readyAt]
    simp (config := {decide := true}) only [resume,eqvLit,↓reduceIte]
    exact onCall root num hf v next
  | opening n next =>
    rw [readyAt]
    simp (config := {decide := true}) only [resume,eqvLit,↓reduceIte]
    exact onOpen root n v next
  | @«unseal» a b i g k j z s e n next =>
    rw [readyAt]
    simp (config := {decide := true}) only [resume,eqvLit,↓reduceIte]
    exact advances (Exec.continueUnseal d γ root x k y j)
      (Good.ready root v.install (Kont.opening n next))
  | @transport a b i g h m r k j z s e o bound mv next =>
    simp (config := {decide := true}) only [readyNext,put,headCons,sndPair,fstPair,tagTree,loTree,
      kOf,aOf,bOf,iOf,qOf,rOf,mark,resume,eqvLit,↓reduceIte]
    exact advances (Exec.continueMove d γ root x k y j h m r)
      (Good.ready root (Holds.guard bound (actualMoves.mp mv) v) next)
  | @wire a b i g w z r k j l s e o wr ww next =>
    simp (config := {decide := true}) only [readyNext,put,headCons,sndPair,fstPair,tagTree,loTree,
      kOf,aOf,bOf,iOf,qOf,rOf,mark,resume,eqvLit,↓reduceIte]
    exact onWire root v wr ww next

#print axioms onReady
end Aperture.PRA.Finite.Expr.Data
