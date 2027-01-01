import ParameterFreeReadersPhysical.GammaInput
import GradedClocks.ClosedOpening.FastCheck

namespace PhysicalGammaReadable
open Aperture.Graded.Port
set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- Explicit executable certificate-producing functions on the literal
original reader source. Every local result is an actual TypedFactor,
not an unverified Boolean acceptance. -/
def gammaTyped : Option (Sigma fun t : FactorPlan => TypedFactor 1 (Plan.initial t.height) t) := do
  let t ← gammaFactor
  let h ← t.checkRootFast 1
  some ⟨t,h⟩

def gammaSuccTyped : Option (Sigma fun t : FactorPlan => TypedFactor 1 (Plan.initial t.height) t) := do
  let t ← gammaSuccFactor
  let h ← t.checkRootFast 1
  some ⟨t,h⟩

theorem gammaTypedFound : gammaTyped.isSome=true := by rfl
theorem gammaSuccTypedFound : gammaSuccTyped.isSome=true := by rfl

#print axioms gammaTypedFound
#print axioms gammaSuccTypedFound

def physicalGamma :=
  let k := gammaTyped.get gammaTypedFound
  let d := k.2.width
  (⟨d, k.2.emitAt (Nat.le_refl d)⟩ :
    Sigma fun d=>Static 1 d (Plan.initial k.1.height))

def physicalGammaSucc :=
  let k := gammaSuccTyped.get gammaSuccTypedFound
  let d := k.2.width
  (⟨d,k.2.emitAt (Nat.le_refl d)⟩ :
    Sigma fun d=>Static 1 d (Plan.initial k.1.height))

theorem physicalGammaReplay {rs ds : List Nat} {s : StaticState 1 physicalGamma.1}
    (h : staticPlay physicalGamma.2 Aperture.Graded.start rs=some (ds,s)) :
    play 1 physicalGamma.1 Aperture.Graded.start ds=some ((projectStatic 1 physicalGamma.1).state s) :=
  strategyPlay physicalGamma.2 h

theorem physicalGammaSuccReplay {rs ds : List Nat} {s : StaticState 1 physicalGammaSucc.1}
    (h : staticPlay physicalGammaSucc.2 Aperture.Graded.start rs=some (ds,s)) :
    play 1 physicalGammaSucc.1 Aperture.Graded.start ds=some ((projectStatic 1 physicalGammaSucc.1).state s) :=
  strategyPlay physicalGammaSucc.2 h

#print axioms physicalGammaReplay
#print axioms physicalGammaSuccReplay
end PhysicalGammaReadable
