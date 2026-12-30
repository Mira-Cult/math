import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaWellWire
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (flip gapAt linkAt liftAt pin eqv eqvHit eqvMiss less)
open BoolCode
variable {M : Type} [Ops M] [Model M]

/-! Exact printed-wire check with fixed reserve d. Child widths shrink;
the movement bound for a hit does not shrink with the remaining
width. A width-zero ticket can be blank or a single hit. -/

def cState (d z r x y : M) := pairN d (pairN z (pairN r (pairN x y)))
def cLeft (u : M) :=
  let e := G u
  let z := F (G e)
  cState (F e) (eqv (wt (F u)) (lit 3) (S z) z) (F (G (G e)))
    (lo (F (G (G (G e))))) (lo (G (G (G (G e)))))
def cRight (u : M) :=
  let e := G u
  cState (F e) (F (G e)) (F (G (G e)))
    (hi (F (G (G (G e))))) (hi (G (G (G (G e)))))
def cHit (d c z r x y : M) :=
  cond r (pullN d c z x y) (pullN d c z y x)
def carr (d b u v x y l t : M) :=
  both (no (test b Z))
    (both (test (F u) (P b)) (both (test (F v) (P b))
      (both (test x (arrow (lo x) (hi x))) (both (test y (arrow (lo y) (hi y)))
        (both (le (height x) d) (both (le (height y) d) (both l t)))))))
def cbox (d b u x y l : M) :=
  both (no (test b Z))
    (both (test (F u) (P b)) (both (test x (uni (lo x))) (both (test y (uni (lo y)))
      (both (le (height x) d) (both (le (height y) d) l)))))
def cBody (d w z r x y l t : M) :=
  let tag := wt w
  let a := wd w
  eqv tag (lit 0) (both (test a Z) (movingN d (gapAt z) (Exec.flip r) x y))
    (eqv tag (lit 1) (cHit d a z r x y)
      (eqv tag (lit 2) (carr d (F w) (F a) (G a) x y l t)
        (eqv tag (lit 3) (cbox d (F w) a x y l) Z)))
def cJoin (u : M) :=
  let e := G (F u)
  cBody (F e) (F (F u)) (F (G e)) (F (G (G e)))
    (F (G (G (G e)))) (G (G (G (G e)))) (F (G u)) (G (G u))
def cRec : TicketFold := ⟨cLeft sym,cRight sym,cJoin sym⟩
def cardN (d w z r x y : M) := cRec.call w (cState d z r x y)
def card (d w z r x y : M) := cardN d w z r x y = O

declare_model_quote qcardN for cardN [d, w, z, r, x, y] unfolding [cardN, TicketFold.call, cState]

theorem cLeftE (u : M) : at1 (cLeft sym) u = cLeft u := by
  simp only [cLeft,cState,wt,omega_quote]
theorem cRightE (u : M) : at1 (cRight sym) u = cRight u := by
  simp only [cRight,cState,omega_quote]
theorem cJoinE (u : M) : at1 (cJoin sym) u = cJoin u := by
  simp only [cJoin,cBody,cHit,carr,cbox,wt,wd,omega_quote]

theorem cFinish (d w z r x y l t : M) :
    cRec.finish w (cState d z r x y) l t = cBody d w z r x y l t := by
  rw [TicketFold.finish,show cRec.decideN = cJoin sym from rfl,cJoinE]
  simp only [cJoin,cState,fstPair,sndPair]

theorem cardLeaf {w : M} (d z r x y : M) (k : F w = Z) :
    cardN d w z r x y = cBody d w z r x y Z Z := by
  rw [cardN,TicketFold.leaf _ _ k,cFinish]

theorem cardFork {w : M} (d z r x y : M) (k : F w ≠ Z) :
    cardN d w z r x y = cBody d w z r x y
      (cardN d (wl w) (eqv (wt w) (lit 3) (S z) z) r (lo x) (lo y))
      (cardN d (wr w) z r (hi x) (hi y)) := by
  rw [cardN,TicketFold.fork _ _ k,cFinish,show cRec.childL = cLeft sym from rfl,
    show cRec.childR = cRight sym from rfl,cLeftE,cRightE]
  simp only [cardN,cLeft,cRight,cState,fstPair,sndPair]

theorem cBodyZero {w : M} (d z r x y a b : M) (k : F w = Z) :
    cBody d w z r x y a b = cBody d w z r x y Z Z := by
  have zero : no (test Z Z) = (Z : M) := by
    unfold no BoolCode.test
    rw [eqvHit _ _ rfl,eqvHit _ _ rfl]
  have loss (t : M) : both Z t = Z := eqvMiss _ _ (Ne.symm (Equations.nz _))
  simp only [cBody,carr,cbox,k,zero,loss]

theorem cardEq (d w z r x y : M) :
    cardN d w z r x y = cBody d w z r x y
      (cardN d (wl w) (eqv (wt w) (lit 3) (S z) z) r (lo x) (lo y))
      (cardN d (wr w) z r (hi x) (hi y)) := by
  by_cases e : F w = Z
  · rw [cardLeaf _ _ _ _ _ e];exact (cBodyZero _ _ _ _ _ _ _ e).symm
  · exact cardFork _ _ _ _ _ e

#print axioms cardEq
end Aperture.PRA.Finite.Expr
