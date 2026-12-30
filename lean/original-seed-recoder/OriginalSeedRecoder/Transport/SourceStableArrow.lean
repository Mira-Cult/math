import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceStableFrame
import OriginalSeedRecoder.Transport.SourceGood

/-! Stability of an arrow uses stability only at its codomain, twice
    weakened, in the context extended by the two actual arrow labels. -/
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


def two (g a b : M) := plus (plus g (double (arr a b))) (wk a)
def twice (a : M) := wk (wk a)
def callTerm (a z : M) := appAt (last (wk z)) (third (wk (wk (wk a))))
def arrCert (a b u : M) := lamAt (double (arr a b)) <| lamAt (wk a) <|
  appAt u <| callBack (twice (arr a b)) (twice b)
    (third (wk (wk (wk (double (arr a b)))))) (callTerm (wk a) (wk (twice (arr a b))))

theorem pickup (g a b t : M) :
    Proves B v d D (plus (plus (plus g (wk a)) t) (wk (twice (arr a b))))
      (callTerm (wk a) (wk (twice (arr a b)))) (feedN (varN Z) (varN (lit 2))) (twice (twice b)) := by
  have f := newest (B:=B) (v:=v) (d:=d) (D:=D) (wk (wk (twice (arr a b))))
    (weak (plus (plus g (wk a)) t))
  have h : wk (wk (twice (arr a b))) = arr (twice (twice a)) (twice (twice b)) := by
    simp only [twice,wkArr]
  have f' : Proves B v d D (plus (plus (plus g (wk a)) t) (wk (twice (arr a b))))
      (last (wk (wk (twice (arr a b))))) (varN Z) (arr (twice (twice a)) (twice (twice b))) := by
    rw [←h];exact f
  exact f'.app (thirdT ..) (machine.normalShift ..) (machine.normalShift ..)

theorem Room.twice (h : Room a d) (u : valid a) : Room (Stable.twice a) d :=
  (h.wk u).wk (vWk u)

theorem arrowT (n : Neat g) (u : valid a) (r : valid b) (k : Room (arr a b) d)
    (st : Proves B v d (consN O (consN O D)) (two g a b) w p
      (arr (double (twice b)) (twice b))) :
    Proves B v d D g (arrCert a b w) (stabArr p) (arr (double (arr a b)) (arr a b)) := by
  have z := vArr u r
  have m : height (arr (wk a) (wk b)) ≤ₚ d := by
    rw [← wkArr,hWk z];exact k.plain
  apply Proves.lam (a:=double (arr a b)) (b:=arr a b) _ n (vDouble z) z (k.full z)
  rw [wkArr a b]
  apply Proves.lam (a:=wk a) (b:=wk b) _ (plusNeat ..) (vWk u) (vWk r) m
  apply Proves.app st _ (nDouble (machine.normalShift ..)) (machine.normalShift ..)
  exact callBackT (plusNeat ..) (vWk (vWk z)) (vWk (vWk r)) (k.twice z)
    ((k.right u r).twice r) (thirdD ..) (pickup ..)

theorem cleanTwo (n : Clean g) (u : Good a) (r : Good b) : Clean (two g a b) :=
  (n.next (u.arr r).double.weaker).next u.weaker.weaker

def anCert (a b : M) := arrCert a (neg b) (negCert (twice b))

theorem arrowNegT (n : Neat g) (u : valid a) (r : valid b) (k : Room (arr a (neg b)) d) :
    Proves B v d D g (anCert a b) (stabArr stabNeg)
      (arr (double (arr a (neg b))) (arr a (neg b))) := by
  have h := (k.right u (vNeg r)).twice (vNeg r)
  have e : twice (neg b) = neg (twice b) := by rw [twice,twice,wkNeg,wkNeg]
  rw [e] at h
  apply arrowT n u (vNeg r) k
  rw [e]
  exact negT (plusNeat ..) (vWk (vWk r)) h

declare_model_quote qtwo for two [a, b, c] at z
declare_model_quote qtwice for twice [a] at z
declare_model_quote qcallTerm for callTerm [a, b] at z
declare_model_quote qarrCert for arrCert [a, b, c] at z
declare_model_quote qanCert for anCert [a, b] at z

#print axioms arrowT
#print axioms arrowNegT
end Stable
end Aperture.PRA.Finite.Expr.Plain
