import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSourceCounteredge
import OrdinalAnalysisAdaptersGroundReaderFunctional436.ElementaryReaderRanks
/-! Every accepted original RCA source certificate is compiled by the
actual finite-type interpretation into a bounded-loop ground reader. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 Aperture.Bridge OrdinalAnalysis

def defaultEnv (Γ : List Ty) : Env Γ :=
  ⟨fun _=>.zero,fun _=>.lam .zero⟩

def actualRCATerm (inp : Ground.Source.Input) (ok : Ground.Source.check false inp=true) : Term [] .nat :=
  sourceCounteredge inp.1 (actualRCACode inp.2 (Ground.Source.sentence inp.1) ok [] (defaultEnv []))
    .nil (defaultEnv [])

theorem actualRCATerm_sound (inp : Ground.Source.Input) (ok : Ground.Source.check false inp=true) :
    Witness inp.1 (actualRCATerm inp ok) := by
  intro f
  unfold actualRCATerm
  exact sourceCounteredge_valid inp.1 (actualRCACode inp.2 (Ground.Source.sentence inp.1) ok [] (defaultEnv [])) .nil (defaultEnv [])
    (actualRCACode_valid inp.2 _ ok [] _) f emptyD trivial

def actualRCAExtract : Extract := fun inp =>
  if h:Ground.Source.check false inp=true then some (actualRCATerm inp h) else none

theorem actualRCAExtract_sound : Sound false actualRCAExtract := by
  intro p t accepted found
  have ok := (Ground.Source.exact false p).mpr accepted
  unfold actualRCAExtract at found
  rw [dite_eq_left ok] at found
  have h:actualRCATerm p ok=t := Option.some.inj found
  rw [←h]
  exact actualRCATerm_sound p ok

theorem actualRCAExtract_covers : Covers false actualRCAExtract := by
  intro p accepted
  unfold actualRCAExtract
  rw [dite_eq_left ((Ground.Source.exact false p).mpr accepted)]
  rfl

def actualRCACompiler := compiler false actualRCAExtract actualRCAExtract_sound actualRCAExtract_covers

#print axioms actualRCATerm
#print axioms actualRCATerm_sound
#print axioms actualRCACompiler
end Ground.Elementary.Functional
