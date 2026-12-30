import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceStableFold

/-! A single implication test at a request. In particular the child
    assumption does not quantify over all future contexts. -/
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


def nextD (t s D : M) := eqv t (lit 4) (consN O (consN O D)) (qDom D s)
def nextG (t a e g : M) :=
  eqv t (lit 4) (two g (interp e (F a)) (interp e (G a)))
    (qCtx g (F a) (interp (View.enter e (F a)) (G a)))
def pack (x v d D g e : M) := pairN x (pairN v (pairN d (pairN D (pairN g e))))
def read {α : Sort _} (f : M → M → M → M → M → M → α) (z : M) :=
  f (F z) (F (G z)) (F (G (G z))) (F (G (G (G z))))
    (F (G (G (G (G z))))) (G (G (G (G (G z)))))
def next (x v d D g e : M) :=
  pack (G (G x)) v d (nextD (F x) (F (G x)) D) (nextG (F x) (G x) e g)
    (rightScope (F x) (F (G x)) e)
def Eligible (x d g e : M) := Clean g ∧ Normal e ∧ Room (interp e x) d
def Promise (x v d D g e : M) :=
  Eligible x d g e → Proves nativeB v d D g (cert e x) (G (descN x))
    (arr (double (interp e x)) (interp e x))

def eligibleN (x d g e : M) :=
  both (tidyN g) (both (BoolCode.test (chScope (raising Z Z) e) e)
    (BoolCode.le (S (S (S (height (interp e x))))) d))
def promiseN (x v d D g e : M) :=
  either (BoolCode.no (eligibleN x d g e))
    (provesN nativeB v d D g (cert e x) (G (descN x))
      (arr (double (interp e x)) (interp e x)))

theorem eligibleIff : eligibleN x d g e = O ↔ Eligible x d g e := by
  simp only [eligibleN,Eligible,Room,View.Normal,BoolCode.both_iff,BoolCode.test_iff,
    BoolCode.le_iff,cleanIff]

theorem promiseIff : promiseN x v d D g e = O ↔ Promise x v d D g e := by
  rw [promiseN,BoolCode.either_iff,BoolCode.no_iff,provesIff,Promise]
  simp only [ne_eq,eligibleIff]
  by_cases z : Eligible x d g e
  · exact ⟨fun q _ => q.resolve_left (fun k => k z),fun r => .inr (r z)⟩
  · exact ⟨fun _ h => (z h).elim,fun _ => .inl z⟩

theorem readPack {α : Sort _} (f : M → M → M → M → M → M → α) (x v d D g e : M) :
    read f (pack x v d D g e) = f x v d D g e := by
  simp only [read,pack,fstPair,sndPair]

declare_model_quote qnextD for nextD [a, b, c] at z
declare_model_quote qnextG for nextG [a, b, c, d] at z
declare_model_quote qpack for pack [a, b, c, d, e, f] at z
declare_model_quote qnext for next [a, b, c, d, e, f] at z
declare_model_quote qeligibleN for eligibleN [a, b, c, d] at z unfolding [eligibleN, raising]
declare_model_quote qpromiseN for promiseN [a, b, c, d, e, f] at z


theorem byPromise
    (step : ∀ x v d D g e : M, (F x ≠ Z → read Promise (next x v d D g e)) → Promise x v d D g e)
    (x v d D g e : M) : Promise x v d D g e := by
  have test (z : M) : at1 (read promiseN sym) z = O ↔ read Promise z := by
    simp only [read,omega_quote,promiseIff]
  have h : ∀ z : M, at1 (read promiseN sym) z = O := by
    apply treeInduction (F sym) _ [read next sym]
    intro z ih
    apply (test _).mpr
    apply step
    intro a
    have l := ih (read next sym) (by simp)
    have b : at1 (read next sym) z = read next z := by simp only [read,omega_quote]
    rw [b,test] at l
    apply l
    simp only [omega_quote,read,next,pack,fstPair]
    exact rightLess a
  have r := (test _).mp (h (pack x v d D g e))
  rw [readPack] at r;exact r

#print axioms byPromise
end Stable
end Aperture.PRA.Finite.Expr.Plain
