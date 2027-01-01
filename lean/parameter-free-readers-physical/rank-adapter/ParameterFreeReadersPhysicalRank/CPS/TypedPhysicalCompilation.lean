import ParameterFreeReadersPhysicalRank.CPS.PositiveAnnotatedChurch
import ParameterFreeReadersPhysicalRank.CPS.NamedCPSCorrect
import ParameterFreeReadersPhysical.CPSAdmission
import ParameterFreeReadersPhysical.FactorCompleteness
import GradedClocks.ClosedOpening.StaticModeRuntime

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Bridge Aperture.Pure Aperture.Pure.LazyCPS
set_option autoImplicit false

/-- The actual literal PR dispatcher, Church source, optimized CPS
compiler, accepted factor and physical root. The width is the exact
finite certificate width; no ordinal information is supplied. -/
def physicalTarget (p : PR 3) (ir : IR) : IR :=
  let c:=churchWithDispatcher p ir
  ((cpsSeed c).run (c.maxName+1)).1

structure TypedPhysicalCompilation (m : Nat) (p : PR 3) (t : Term) where
  source : IR
  original : source.erase []=some t
  sourceChecked : source.sourceChecked m 0 []
  pureErasure : VeblenWitness.DirectIR.pureErase [] (physicalTarget p source)=
    some (code (PRSource.elaborate p t) T.var (.lam .z))
  plan : FactorPlan
  actualFactor : factor [.port] (physicalTarget p source)=some plan
  certificate : TypedFactor m (Plan.initial plan.height) plan

namespace TypedPhysicalCompilation
variable {m : Nat} {p : PR 3} {t : Term} (C : TypedPhysicalCompilation m p t)

def width : Nat := C.certificate.width
def root : Static m C.width (Plan.initial C.plan.height) :=
  C.certificate.emitAt (Nat.le_refl C.width)

theorem rootMode : C.root.mode=C.plan.modeAt (Plan.initial C.plan.height) :=
  C.certificate.emittedMode _

theorem rootCompiles : ∃ s, C.plan.launch m C.width=some s :=
  C.certificate.compilesAt (Nat.le_refl C.width)
end TypedPhysicalCompilation

/-- Every closed typed numerical reader has an actual finite-width
accepted physical factor program for its literal PR3 dispatcher,
with its pure erasure equal to the independently justified CPS code.
This does not yet assert adequacy of the actual runtime query tree. -/
theorem typedNumericPhysical (p : PR 3) {m : Nat} {t : Term}
    (h : LevelTyped m [] t .nat) : Nonempty (TypedPhysicalCompilation m p t) := by
  obtain ⟨ir,he,hc,_,hch,hce⟩:=typedNumericChurch p h
  let c:=churchWithDispatcher p ir
  obtain ⟨ht,hf⟩:=cpsSeedChecked hch (c.maxName+1)
  obtain ⟨f,hf',⟨cert⟩⟩:=checkedRootAdmitted hf ht
  have hE : VeblenWitness.DirectIR.pureErase [] (physicalTarget p ir)=
      some (code (PRSource.elaborate p t) T.var (.lam .z)) :=
    cpsSeedErase hce (c.maxName+1) (Nat.lt_succ_self _)
  exact ⟨⟨ir,he,hc,hE,f,hf',cert⟩⟩

open ParameterFreeReaders.Buchholz in
theorem positiveReaderPhysical (m k : Nat) (hm : 0<m) :
    Nonempty (TypedPhysicalCompilation m (positiveDispatchPR m k) (positiveReader m k hm)) :=
  typedNumericPhysical _ (positiveReaderLevel m k hm)

open ParameterFreeReaders.Buchholz in
theorem cutReaderPhysical {m k : Nat} (d : CutTIProgram m k) :
    Nonempty (TypedPhysicalCompilation m (cutDispatchPR m k) d.reader) :=
  typedNumericPhysical _ d.readerLevel

#print axioms TypedPhysicalCompilation.rootMode
#print axioms TypedPhysicalCompilation.rootCompiles
#print axioms typedNumericPhysical
#print axioms positiveReaderPhysical
#print axioms cutReaderPhysical
end ParameterFreeReaders.PhysicalPlacement
