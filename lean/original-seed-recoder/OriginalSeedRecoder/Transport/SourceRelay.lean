import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceBranch
import OriginalSeedRecoder.Transport.SourceAtomBand
import OriginalSeedRecoder.Transport.SourceBindCases

/-! A single literal PR traversal constructs all transport certificates.
    The argument L is only the straight-line atomic table. In particular
    it is not called on a whole formula or on an unbounded proof search. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)


open Graded.PrimitiveDescent.Walk (Journey)
open JourneyLaw

def bag (v n f r b z w : M) :=
  pairN v (pairN n (pairN f (pairN r (pairN b (pairN z w)))))
def restore {α : Sort _} (q : M → M → M → M → M → M → M → α) (p : M) :=
  let tail := G (G (G (G p)))
  q (F p) (F (G p)) (F (G (G p))) (F (G (G (G p)))) (F tail) (F (G tail)) (G (G tail))
theorem restored {α : Sort _} (q : M → M → M → M → M → M → M → α) (v n f r b z w : M) :
    restore q (bag v n f r b z w) = q v n f r b z w := by
  simp only [restore,bag,fstPair,sndPair]

def grab (k : Nat) (p v n f r b z _w : M) :=
  let x := F p
  let y := G p
  let i := width (ports z)
  match k with
  | 3 => bag v n r f (reverse b) (tower b z p) (retreat b (tower b z p) p i)
  | 4 => bag v n r f (reverse b) (alcove b z x y) (before b z x y)
  | 5 => bag v n f r b (andBand b z x y) (askChild b (andBand b z x y) x (S i))
  | 6 => bag v n f r b (orBand b z x y x) (askChild b (orBand b z x y x) x (S (S i)))
  | 7 => bag v (nBound x z n) f r (underB b x) (allChild b z x y) (allInput b z x y)
  | _ => bag v (nBound x z n) f r (underB b x) (exChild b z x y) (exInput b z x y)

def hand (k : Nat) (p l v n f r b z w : M) :=
  let x := F p
  let y := G p
  let i := S (S (width (ports z)))
  match k with
  | 4 => bag v n f r b (tower b z x) (appAt w l)
  | 5 => bag v n f r b (andBand b z x y) (askChild b (andBand b z x y) y i)
  | _ => bag v n f r b (orBand b z x y y) (askChild b (orBand b z x y y) y i)

def splice (k : Nat) (p l j _v _n _f _r b z w : M) :=
  let x := F p
  let y := G p
  match k with
  | 3 => negPacket b z p w l
  | 4 => arrowPacket b z x j
  | 5 => andCert b z x y w l j
  | 6 => orCert b z x y w l j
  | 7 => allCert b z x y w l
  | _ => exCert b z x y w l

declare_model_quote qSourcebag for bag [v, n, f, r, b, z, w]
@[omega_quote] theorem qSourcegrab (k : Nat) (p v n f r b z w : PR 1) (u : M) :
    at1 (grab k p v n f r b z w) u = grab k (at1 p u) (at1 v u) (at1 n u) (at1 f u) (at1 r u) (at1 b u) (at1 z u) (at1 w u) := by
  unfold grab
  dsimp only
  split <;> simp only [omega_quote]
@[omega_quote] theorem qSourcehand (k : Nat) (p l v n f r b z w : PR 1) (u : M) :
    at1 (hand k p l v n f r b z w) u = hand k (at1 p u) (at1 l u) (at1 v u) (at1 n u) (at1 f u) (at1 r u) (at1 b u) (at1 z u) (at1 w u) := by
  unfold hand
  dsimp only
  split <;> simp only [omega_quote]
@[omega_quote] theorem qSourcesplice (k : Nat) (p l j v n f r b z w : PR 1) (u : M) :
    at1 (splice k p l j v n f r b z w) u = splice k (at1 p u) (at1 l u) (at1 j u) (at1 v u) (at1 n u) (at1 f u) (at1 r u) (at1 b u) (at1 z u) (at1 w u) := by
  unfold splice
  dsimp only
  split <;> simp only [omega_quote]


def engine (L : PR 1) : Journey where
  atom k p u := at1 L (pairN (pairN (lit k) p) u)
  first k p u := restore (grab k p) u
  second k p u l := restore (hand k p l) u
  finish k p u l j := restore (splice k p l j) u

def make (L : PR 1) (v n f r b z x w : M) :=
  runJ (engine L) x (bag v n f r b z w)

@[omega_quote] theorem qMake (L : PR 1) (v n f r b z x w : PR 1) (u : M) :
    at1 (make L v n f r b z x w) u =
      make L (at1 v u) (at1 n u) (at1 f u) (at1 r u) (at1 b u) (at1 z u) (at1 x u) (at1 w u) := by
  simp only [make,runJ,result,omega_quote]

#print axioms qMake
end Relay
end Aperture.PRA.Finite.Expr.Plain
