import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceEmit
import OriginalSeedRecoder.Transport.OmegaInterp
import OriginalSeedRecoder.Transport.ReviewSequent
import OriginalSeedRecoder.Arithmetic.PRAEvery

/-! Absolute allocated names for the two sequent sides. The numerical
    test checks equal widths and then all matching positions. It is a
    single PR program on five arbitrary model arguments. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
def port (f e a : M) := cond f (View.interp e a) (View.neg (View.interp e a))

def Ports (f e g xs ns : M) :=
  width xs = width ns ∧
    ∀ i, i <ₚ width xs → Var g (slot i ns) (port f e (slot i xs))

def wires (f e g xs ns : M) := pairN f (pairN e (pairN g (pairN xs ns)))
def portValue (a : M) :=
  let i := F a
  let r := G a
  let f := F r
  let e := F (G r)
  let g := F (G (G r))
  let xs := F (G (G (G r)))
  let ns := G (G (G (G r)))
  knowsN g (slot i ns) (port f e (slot i xs))
def portAt : PR 2 := Code.one (portValue sym) (Code.pair (.proj 0) (.proj 1))
def portsTestN (f e g xs ns : M) :=
  both (BoolCode.test (width xs) (width ns))
    (at2 (Rows.every portAt) (width xs) (wires f e g xs ns))

declare_model_quote qPort for port [f, e, a]

declare_model_quote qPortValue for portValue [a]

declare_model_quote qPortsTest for portsTestN [a, b, c, d, e] unfolding [portsTestN, wires]

theorem portAtValue (i f e g xs ns : M) :
    at2 portAt i (wires f e g xs ns) = knowsN g (slot i ns) (port f e (slot i xs)) := by
  rw [at2,portAt,oneE,pairE,Equations.proj,Equations.proj]
  change at1 (portValue sym) (pairN i (wires f e g xs ns)) = _
  rw [qPortValue,qSym]
  simp only [portValue,wires,fstPair,sndPair]

theorem portsIff {f e g xs ns : M} :
    portsTestN f e g xs ns = O ↔ Ports f e g xs ns := by
  rw [portsTestN,BoolCode.both_iff,BoolCode.test_iff,Rows.everyIff,Ports]
  simp only [portAtValue,varIff]

def portsTest {a b c d e : M → M}
    (f : Num a) (v : Num b) (g : Num c) (xs : Num d) (ns : Num e) :
    Test fun u => Ports (a u) (b u) (c u) (d u) (e u) := by
  refine ⟨portsTestN f.code v.code g.code xs.code ns.code,?_⟩
  intro i;rw [qPortsTest,f.eval,v.eval,g.eval,xs.eval,ns.eval,portsIff]

#print axioms portsIff
end Aperture.PRA.Finite.Expr.Plain
