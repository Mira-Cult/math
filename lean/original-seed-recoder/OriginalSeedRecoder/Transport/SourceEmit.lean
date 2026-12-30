import OriginalSeedRecoder.Transport.SourceNames
import OriginalSeedRecoder.Transport.ReviewValues

/-! Direct equations, no source correctness premise. A source program is
    obtained by visiting the proof at the *actual* packed port vector. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk

def emitN (v n a b l p : M) := visit emitter p (portsN v n a b l)
def rowN (p : M) := visit scanner p Z
def descN (x : M) := readN outline Z x
def picked (i x : M) := consN (slot i x) (Checker.updateM Z i x)
def frontN (l x : M) := useN l (head x)
def newLN (s l : M) := cond s (S l) l
def newNN (s l n : M) := cond s (consN l n) n
def markN (v s i x : M) := readN marking (pairN v (pairN s i)) x
def numberN (v n l x : M) := result numberMachine (quadruple x) (pairN x (pairN v (pairN n l)))
def applyN (v n l t p w : M) := cond (F t) (feedN p (numberN v n l (G t))) (sealN p w)
def noWire (x : M) := arrN x blankN

variable (v n a b l s i x y z e : E) (r : Fin 1 → M)
@[pra_eval] theorem firstE :
    eval (firstP x) r = head (eval x r) := by
  rw [firstP,Exec.getAtE,constE]
  change head (Rows.drop Z (eval x r)) = _
  rw [dropZ]
@[pra_eval] theorem tickE : eval (Walk.tick l i) r = useN (eval l r) (eval i r) := by
  rw [Walk.tick,variE,subE,incE];rfl
@[pra_eval] theorem frontE : eval (frontP l x) r = frontN (eval l r) (eval x r) := by
  change eval (Walk.tick l (firstP x)) r = _
  rw [tickE,firstE];rfl
@[pra_eval] theorem pickedE :
    eval (focusP i x) r = picked (eval i r) (eval x r) := by
  rw [focusP,consCodeN,Exec.getAtE,Checker.updateE,constE];rfl
@[pra_eval] theorem scanE : eval (Walk.scan x) r = rowN (eval x r) := by
  simp only [rowN,visit,Walk.scan,pra_eval];rfl
@[pra_eval] theorem descE : eval (Walk.describe x) r = descN (eval x r) := by
  rw [Walk.describe,readE,constE];rfl
@[pra_eval] theorem idxE (j : Nat) : eval (idx j) r = varN (lit j) := by
  rw [idx,variE,constE]
@[pra_eval] theorem newLE : eval (newL s l) r = newLN (eval s r) (eval l r) := by
  rw [newL,chooseE,incE];rfl
@[pra_eval] theorem newNE : eval (newN s l n) r = newNN (eval s r) (eval l r) (eval n r) := by
  rw [newN,chooseE,consCodeN];rfl
@[pra_eval] theorem markE : eval (markW v s i x) r =
    markN (eval v r) (eval s r) (eval i r) (eval x r) := by
  simp only [markW,markN,pra_eval]
@[pra_eval] theorem numberE :
    eval (numP v n l x) r = numberN (eval v r) (eval n r) (eval l r) (eval x r) := by
  simp only [numP,numberN,pra_eval]
@[pra_eval] theorem applyE : eval (applyP v n l x y z) r =
    applyN (eval v r) (eval n r) (eval l r) (eval x r) (eval y r) (eval z r) := by
  simp only [applyP,applyN,pra_eval]
@[pra_eval] theorem noWireE : eval (notW x) r = noWire (eval x r) := by
  simp only [notW,noWire,pra_eval]
#print axioms frontE
end Aperture.PRA.Finite.Expr.Plain
