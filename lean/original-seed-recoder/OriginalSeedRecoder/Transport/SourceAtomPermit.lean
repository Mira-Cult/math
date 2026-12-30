import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceAtomEq
import OriginalSeedRecoder.Transport.SourceAtomMem
import OriginalSeedRecoder.Transport.SourcePlace
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss ltLit)
open BoolCode (both either)
namespace Relay
open Checker (bin normT normN normF dataN pairEq FormData formShape termSub)
variable {M : Type} [Ops M] [Model M]
variable {s i j k e d a b x y t c n f r l u w h v D g : M}
variable {z : M}
def eqPacket (b z f r t x y w : M) :=
  eqCert (ports z) (scope z) (A b) (I b) (J b) (K b) f r t x y w
def memPacket (v b z n f r t x y w : M) :=
  memCert v (ports z) (scope z) n (A b) (I b) (J b) (K b) f r t x y w
declare_model_quote qeqPacket for eqPacket [a, b, c, d, e, f, g, h] at z
declare_model_quote qmemPacket for memPacket [a, b, c, d, e, f, g, h, i, j] at z
theorem atomicEq :
    Permit v d c n f r b z (bin 1 t (pairN x y)) w (eqPacket b z f r t x y w) := by
  intro h src
  obtain ⟨_,_,k,_,wf,_,ok,en,_,lr,rl⟩ := h
  rw [Input,sinkEq,chosen] at src
  refine eqT ok k en lr rl wf ?_
  by_cases a : chosenN (S (A b)) (I b) x = Z
  · rw [a,condZ] at src
    rw [a,condZ,condZ,condZ]
    exact src
  · rw [condNZ a,ghostGrow,portsGrow,originGrow] at src
    rw [condNZ a,condNZ a,condNZ a]
    exact src

theorem atomicMem :
    Permit v d c n f r b z (bin 2 t (pairN x y)) w (memPacket v b z n f r t x y w) := by
  intro h src
  obtain ⟨_,lim,k,_,wf,can,ok,en,nums,lr,rl⟩ := h
  rw [Input,sinkMem] at src
  exact memT ok k en lr rl wf lim can nums src

#print axioms atomicEq
#print axioms atomicMem
end Relay
end Aperture.PRA.Finite.Expr.Plain
