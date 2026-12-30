import StockSponsorPRADelayedJobValid

/-!
**Search terms** · recursive delivery | smaller calls | numerical endpoint conditions
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.Code (one two pair)
open Aperture.PRA
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000


open Static (Rep)
open Static.Numerals (Gauge)
open RichGentzen (Br E Line)
variable {a b c d e : M → M}

variable {P Q : M → Prop} {D n : M}

open NumberRank (runc)
variable {p t v H T : M}
noncomputable section

def Need (D n : M) (P Q : M → Prop) (k j T : M) :=
  at1 height j <ₚ k → Valid D n P Q (pairN j T)

variable {k : M}

theorem Need.starting (h : Need D n P Q k (start p H) T) (lt : load p <ₚ k) :
    Start D n Q p H T := by
  have x := (h (by rw [rank_start]; exact lt)).1
  simp only [fstPair,sndPair,start] at x
  exact x trivial

theorem Need.advancing (h : Need D n P Q k (advance p v H) T) (lt : load p <ₚ k) :
    Advance D n Q p v H T := by
  have x := (h (by rw [rank_advance]; exact lt)).2.1
  simp only [fstPair,sndPair,advance] at x
  exact x trivial

theorem Need.working (h : Need D n P Q k (work t p H) T) (lt : runc (load p) t <ₚ k) :
    Work D n P Q t p H T := by
  have x := (h (by rw [work_rank]; exact lt)).2.2
  simp only [fstPair,sndPair,work] at x
  exact x trivial

structure Setup (D n : M) (P Q : M → Prop) : Prop where
  terms : Terms D P
  gauges : Gauges (ePM O n) P Q
  hp : QF P
  hq : QF Q

theorem Setup.clean (u : Setup D n P Q) (g : Q p) :
    top p = ePM O n ∧ Clean (col p) := u.gauges.clean u.terms u.hq p g

theorem Setup.motion (u : Setup D n P Q) (g : Q p) (root : Roots D n H)
    {x y d : M} (hx : Numeric.Safe Z x) (hy : Numeric.Safe Z y)
    (mem : memM (sPosM (view p x)) H = O)
    (line : lineCheckM d H = O ∧ lineEndsM d = pairN x y) :
    Delivers H (view p y) (move p x y d H) T := by
  obtain ⟨head,col⟩ := u.clean g
  apply move_ok _ _ _ _ _ _ _ col hx hy _ mem line.1 line.2
  · rw [head]; exact Numeric.safe_p ..
  rw [head]; exact root.2.1

theorem Setup.join (u : Setup D n P Q) (g : Q p) (root : Roots D n H)
    {x y d z : M} (hx : Numeric.Safe Z x) (hy : Numeric.Safe Z y)
    (line : lineCheckM d (G z) = O ∧ lineEndsM d = pairN x y)
    (piece : Delivers H (view p x) z (complete (move p x y d (G z)) T)) :
    Delivers H (view p y) (joinPieces z (move p x y d (G z))) T :=
  stitch piece (u.motion g (root.keep piece.1) hx hy piece.2.1 line)

#print axioms Setup.join
end
end StockSponsor.PRA.Delayed.Linked
