import OriginalSeedRecoder.Transport.ZeroExchange

/-! Closed traversal normalizes terms. Only cancellation at a literal
stored slot needs a normality hypothesis; all substitution outputs
are automatically normalized. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code
open Exec (leOrLt)
variable {M : Type} [Ops M] [Model M]

theorem shiftZero (i k : M) : cutoff i k Z = i := by
  rcases leOrLt k i with h|h
  · rw [Printer.shiftHigh h,addZ]
  · rw [Printer.shiftLow h]

namespace Printer
variable (p : Printer)
def normal (x : M) := p.shift x Z Z = x

theorem reprint (x i k : M) : p.shift x i Z = p.shift x k Z := by
  refine byFour (fun x i k _ _ => p.shift x i Z = p.shift x k Z)
    ?_ ?_ ?_ ?_ x i k Z Z
  · unfold shift act; cert_matrix
  · intro i k _ _;rw [shiftZ,shiftZ]
  · intro t l r i k _ _ h;rw [shiftAt _ h,shiftAt _ h,shiftZero,shiftZero]
  · intro t l r i k _ _ h il ir;rw [shiftNode _ h,shiftNode _ h,il,ir]

theorem ignorePrint (x i k a : M) :
    p.plug (p.shift x k Z) i a = p.plug x i a := by
  refine byFour (fun x i k a _ => p.plug (p.shift x k Z) i a = p.plug x i a)
    ?_ ?_ ?_ ?_ x i k a Z
  · unfold shift plug act; cert_matrix
  · intro i k _ _;rw [shiftZ]
  · intro t l r i k _ _ h;rw [shiftAt _ h,shiftZero,plugV,plugAt _ h]
  · intro t l r i k _ _ h il ir;rw [shiftNode _ h,plugSmart _ h,plugNode _ h,il,ir]

theorem normalShift (x i a : M) : p.normal (p.shift x i a) := by
  rw [normal,reprint _ _ Z i,liftJoin _ _ _ _ _ _ (leR _) (leParts _ _),addZ]

theorem normalPlug (x i a : M) : p.normal (p.plug x i a) := by
  have h := p.crossAt x i Z Z a (leZ _)
  rw [addZ,ignorePrint] at h
  exact h.symm

def openWith (x a : M) := p.plug x Z a
def weaken (x : M) := p.shift x Z O

theorem cancelOpen (x a : M) (h : p.normal x) : p.openWith (p.weaken x) a = x := by
  unfold openWith weaken
  exact (p.cancelAt x Z Z Z a (leR _) (leZ _)).trans h

theorem weakenOpen (x i a : M) : p.plug (p.weaken x) (S i) a = p.weaken (p.plug x i a) := by
  have h := p.crossAt x i Z O a (leZ _)
  rw [show O = S (Z : M) from rfl,addS,addZ] at h
  exact h

theorem normalNum (i : M) : p.normal (number i) := p.actNum ..
theorem normalVar (i : M) : p.normal (variableN i) := by
  rw [normal,shiftVar,shiftZero]

theorem plugNum (x i a : M) : p.plug (number x) i a = number x := p.actNum ..
theorem shiftNum (x i a : M) : p.shift (number x) i a = number x := p.actNum ..

#print axioms normalPlug
end Printer
end Aperture.PRA.Finite.Expr
