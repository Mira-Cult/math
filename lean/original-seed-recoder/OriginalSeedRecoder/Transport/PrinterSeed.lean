import OriginalSeedRecoder.Transport.ZeroMatrix
import OriginalSeedRecoder.Arithmetic.PRANative
import OriginalSeedRecoder.Arithmetic.PRADigits
import PrimitiveDescent.Internal.PRDescentNumericalCore

/-! Exact numerical compiler interface in arbitrary models.
    Every component is a function of the raw code; in particular,
    no data may be smuggled in as an auxiliary certificate. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

def quadruple (x : M) := x ⊕ₚ x ⊕ₚ (x ⊕ₚ x)
def result (w : Machine) (b i : M) :=
  G (F (PRA.run (Walk.advance w) b (pairN (at1 w.enter i) Z)))
def maximumN (a b : M) := cond (b ⊖ₚ a) a b

@[pra_eval] theorem leftN (x : E) (a : Fin 1 → M) :
    eval (left x) a = F (eval x a) := oneE ..
@[pra_eval] theorem rightN (x : E) (a : Fin 1 → M) :
    eval (right x) a = G (eval x a) := oneE ..
@[pra_eval] theorem consCodeN (x y : E) (a : Fin 1 → M) :
    eval (consCode x y) a = consN (eval x a) (eval y a) := by
  rw [consCode,incE,pairE];rfl
@[pra_eval] theorem viaN (x y : E) (a : Fin 1 → M) :
    eval (via x y) a = at1 x (eval y a) := oneE ..
@[pra_eval] theorem argN (a : Fin 1 → M) : eval arg a = a 0 := Equations.proj _ _
@[pra_eval] theorem fourN (x : E) (a : Fin 1 → M) :
    eval (four x) a = quadruple (eval x a) := by simp only [four,quadruple,pra_eval]
@[pra_eval] theorem maximumE (x y : E) (a : Fin 1 → M) :
    eval (Walk.maximum x y) a = maximumN (eval x a) (eval y a) := by
  simp only [Walk.maximum,ltIf,maximumN,pra_eval]
@[pra_eval] theorem walkE (w : Machine) (b i : E) (a : Fin 1 → M) :
    eval (Walk.run w b i) a = result w (eval b a) (eval i a) := by
  simp only [Walk.run,result,pra_eval,lit]

def visit (K : Kit) (p e : M) := result K.walk (quadruple p) (pairN p e)
def portsN (g n a b l : M) := pairN g (pairN n (pairN a (pairN b l)))
def bodyN (g p : M) := visit emitter p (portsN g Z Z Z O)
def reserveN (p : M) := F (visit scanner p Z) ⊕ₚ lit 16
def widthN (g p : M) := maximumN (reserveN p) (F (G (bodyN g p)))
def ticketN (d n p : M) := result printProg (quadruple p) (pairN d (pairN n p))
def payloadN (g p : M) := ticketN (widthN g p) (F (bodyN g p)) (bodyN g p)

@[pra_eval] theorem portsE (g n a b l : E) (z : Fin 1 → M) :
    eval (portsP g n a b l) z = portsN (eval g z) (eval n z) (eval a z) (eval b z) (eval l z) := by
  simp only [portsP,portsN,pra_eval]
@[pra_eval] theorem bodyE (g p : E) (z : Fin 1 → M) :
    eval (printBody g p) z = bodyN (eval g z) (eval p z) := by
  simp only [printBody,bodyN,visit,pra_eval,lit,O]
@[pra_eval] theorem reserveE (p : E) (z : Fin 1 → M) :
    eval (budget p) z = reserveN (eval p z) := by
  simp only [budget,scan,reserveN,visit,pra_eval];rfl
@[pra_eval] theorem writeProgE (d n p : E) (z : Fin 1 → M) :
    eval (writeProg d n p) z = ticketN (eval d z) (eval n z) (eval p z) := by
  simp only [writeProg,ticketN,pra_eval]

theorem builds (g p : M) :
    at1 Walk.buildCode (pairN g p) = pairN (widthN g p) (pairN g (payloadN g p)) := by
  simp only [at1,Walk.buildCode,stamp,pra_eval,payloadN,widthN]

theorem header (g p : M) :
    let s := at1 Walk.buildCode (pairN g p)
    F s = widthN g p ∧ F (G s) = g ∧ G (G s) = payloadN g p := by
  simp only [builds,fstPair,sndPair,and_self]

theorem z2Header (p : M) :
    at1 z2Code p = pairN (widthN Z p) (pairN Z (payloadN Z p)) := by
  change eval (via Walk.buildCode (pair (constant 0) arg)) (push p Fin.elim0) = _
  rw [viaN,pairE,constE,argN,arg0]
  exact builds _ _

#print axioms builds
#print axioms z2Header
end Aperture.PRA.Finite.Printer