import ParameterFreeReadersPhysicalRank.CPS.NamedCPSErase
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Pure Aperture.Pure.LazyCPS
open ParameterFreeReaders.VeblenWitness.DirectIR (pureErase)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
local infixr:55 " ⇒ " => Form.arr
local infixl:65 " @@" => IR.app

theorem convertState (raw : IR) (b : Nat) : ((convert raw).run b).2=b+7 := rfl

def convertRawIR (raw : IR) (b : Nat) : IR :=
  let K0 := V ((X⇒X)⇒X⇒X)⇒.out
  let F := X⇒C X
  let K1 := (X⇒C X)⇒.out
  let H := X⇒.out
  let step := IR.lam (b+5) H (IR.lam (b+6) X (.var (b+1) F@@.var (b+6) X@@.var (b+5) H))
  let xx := IR.lam (b+3) X (IR.lam (b+4) H (.spec raw H@@step@@.var (b+4) H@@.var (b+3) X))
  let ff := IR.lam (b+1) F (IR.lam (b+2) K1 (.var (b+2) K1@@xx))
  .gen true (.lam b K0 (.var b K0@@ff))

theorem convertRun (raw : IR) (b : Nat) :
    (convert raw).run b=(convertRawIR raw b,b+7) := rfl

theorem convertErase (ns : List Nat) (b j i : Nat)
    (hb : Below ns b) (hj : findName j ns=some i) :
    pureErase ns ((convert (.var j N)).run b).1=some (numericV (.var i)) := by
  have hlt := hb j (findNameMem hj)
  rw [convertRun]
  simp (disch := omega) [convertRawIR,pureErase,findName,hj,numericV,numericF,numericG,
    shift2,Aperture.Pure.shift,ren,liftRen,Aperture.Pure.extend, show j≠b by omega, show j≠b+1 by omega, show j≠b+2 by omega, show j≠b+3 by omega, show j≠b+4 by omega]

theorem namedCpsDrawRun (k : IR) (b : Nat) :
    (cps .draw k).run b =
      (.port (.lam b N (k@@((convert (.var b N)).run (b+1)).1)),b+8) := rfl

#print axioms convertState
#print axioms namedCpsDrawRun
end ParameterFreeReaders.PhysicalPlacement
