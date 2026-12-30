import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroRule

/-! The primitive-recursive operation substituting a single closed
argument in an arbitrary static certificate. Only a binder's left
subtree increases the cutoff. The private ticket fields are immutable. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (eqv eqvLit)
variable {M : Type} [Ops M] [Model M]

def childIndex (k i : M) := eqv k (lit 1) (S i) (eqv k (lit 2) (S i) i)
def markImage (k a b j q r i v : M) :=
  eqv k (lit 6) (mark k (machine.plug a i v) Z (castPlug j i v) q r)
    (mark k (machine.plug a (S i) v) (machine.plug b (S i) v)
      (eqv k (lit 0) j (eqv k (lit 7) j (machine.plug j i v))) q r)

def markRun (u : M) :=
  let h := head (F (F u))
  let p := G (F u)
  tree (markImage (kOf h) (aOf h) (bOf h) (iOf h) (qOf h) (rOf h) (F p) (G p))
    (F (G u)) (G (G u))
def markLeft (u : M) := pairN (childIndex (kOf (head (F u))) (F (G u))) (G (G u))

def specialTR : Recursor := ⟨Z,markLeft sym,G sym,markRun sym⟩
def special (c i a : M) := specialTR.go c (pairN i a)

declare_model_quote qZchildIndex for childIndex [k, i]

declare_model_quote qZmarkImage for markImage [k, a, b, j, q, r, i, v]

declare_model_quote qZspecial for special [c, i, a]

theorem specialNil (i a : M) : special Z i a = Z := by
  rw [special,Recursor.leaf]
  simp only [specialTR,omega_quote]

theorem specialRow (k a b j q r l z i v : M) :
    special (tree (mark k a b j q r) l z) i v =
      tree (markImage k a b j q r i v) (special l (childIndex k i) v) (special z i v) := by
  rw [special,Recursor.fork]
  simp only [special,specialTR,markLeft,markRun,omega_quote,sym,fstPair,sndPair,tagTree,
    kOf,aOf,bOf,iOf,qOf,rOf,mark]

#print axioms specialRow
end Aperture.PRA.Finite.Expr
