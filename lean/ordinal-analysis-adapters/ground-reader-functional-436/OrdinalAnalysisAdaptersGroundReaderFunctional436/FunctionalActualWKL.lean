import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalActualRCA
import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLSimple
import OrdinalAnalysisAdaptersGroundReaderFunctional436.BoundedCounteredge
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 Aperture.Bridge OrdinalAnalysis
open Ground.Negative.WKLSimple WKLFinite
def actualWKLCode (inp : Ground.Source.Input) (ok : Ground.Source.check true inp=true) :
    SequentCode WContext [simpleSentence] (Ground.Source.sentence inp.1) :=
  actualWKLAsSimplePremise inp.2 _ ok WContext (defaultEnv _)
def actualWKLRawTerm (inp : Ground.Source.Input) (ok : Ground.Source.check true inp=true) :
    Term WContext .nat :=
  sourceCounteredge inp.1 (actualWKLCode inp ok) (Pack.args (contextWitness [simpleSentence]) [])
    (defaultEnv _)
theorem actualWKLRawTerm_sound (inp : Ground.Source.Input) (ok : Ground.Source.check true inp=true)
    (f : F) : Ground.Source.failure inp.1 f ((actualWKLRawTerm inp ok).den f actualEnv) := by
  let g := Ground.Small.Op.val Ground.RelativeFrontend.envelope f
  let δ : DEnv WContext := bindEnv (contextWitness [simpleSentence]) emptyD ((contextMajorant []).den g emptyD)
  have he : StrongEnv actualEnv δ := strongBindEnv (Γ:=[]) (ρ:=emptyD) (δ:=emptyD)
    (contextWitness [simpleSentence]) (fun {_} i=>nomatch i) (contextMajorantStrong g emptyD)
  let c := sourceChallenge inp.1 (defaultEnv WContext)
  have hc := c.strongMajor f g (envelopeStrong f) actualEnv δ he
  have ctx := contextValid (actualWKLCode inp ok) (defaultEnv WContext) f g (envelopeStrong f)
    actualEnv δ he (c.den f actualEnv) (c.major.den g δ) hc
  have x : (Pack.args (contextWitness [simpleSentence]) []).den f actualEnv=contextWitnessValue :=
    Pack.args_den _ _ f emptyD _
  unfold actualWKLRawTerm
  apply sourceCounteredge_valid inp.1 _ _ _
    (actualWKLAsSimplePremise_valid inp.2 _ ok _ _) f actualEnv
  rw [x]
  exact ctx

def actualWKLTerm (inp : Ground.Source.Input) (ok : Ground.Source.check true inp=true) : Term [] .nat :=
  eliminateCounteredge inp.1 (actualWKLRawTerm inp ok)
theorem actualWKLTerm_sound (inp : Ground.Source.Input) (ok : Ground.Source.check true inp=true) :
    Witness inp.1 (actualWKLTerm inp ok) :=
  eliminateCounteredgeSound inp.1 (actualWKLRawTerm inp ok) (actualWKLRawTerm_sound inp ok)

def actualWKLExtract : Extract := fun inp =>
  if h:Ground.Source.check true inp=true then some (actualWKLTerm inp h) else none

theorem actualWKLExtract_sound : Sound true actualWKLExtract := by
  intro p t accepted found
  have ok := (Ground.Source.exact true p).mpr accepted
  unfold actualWKLExtract at found
  rw [dite_eq_left ok] at found
  have h:actualWKLTerm p ok=t := Option.some.inj found
  rw [←h]
  exact actualWKLTerm_sound p ok

theorem actualWKLExtract_covers : Covers true actualWKLExtract := by
  intro p accepted
  unfold actualWKLExtract
  rw [dite_eq_left ((Ground.Source.exact true p).mpr accepted)]
  rfl

def actualWKLCompiler := compiler true actualWKLExtract actualWKLExtract_sound actualWKLExtract_covers

#print axioms actualWKLRawTerm_sound
#print axioms actualWKLTerm
#print axioms actualWKLTerm_sound
#print axioms actualWKLCompiler
end Ground.Elementary.Functional
