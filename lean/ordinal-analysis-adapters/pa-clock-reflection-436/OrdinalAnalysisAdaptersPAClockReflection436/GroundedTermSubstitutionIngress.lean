import OrdinalAnalysisAdaptersPAClockReflection436.AcceptedTermSubstitutionIngress
import OrdinalAnalysisAdaptersPAClockReflection436.PairedTerminalOutput
import OrdinalAnalysisAdaptersPAClockReflection436.GroundedSubstitutionPrinter
import OrdinalAnalysisAdaptersPAModel436.SourceGroundingPrinter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
/-- Exact grounded source end-sequent, retaining caller's side word. -/
def groundedSourceEnd (f e w:PR k):PR k:=prepend (positivePR (groundPR (one second f) e)) w

theorem groundedSourceEndRead (f e w:PR k)(v:Fin k→M):
    eval (groundedSourceEnd f e w) v=consN (rawPos (ground (G (eval f v)) (eval e v))) (eval w v):=by
  unfold groundedSourceEnd prepend positivePR
  simp only [incE,pairE,Equations.zero,groundPrinter,oneE,gE];rfl

def groundedSubBody (d e:PR k)(n:Nat):PR k:=two (sourceGroundBodyPR n) d e
def groundedSubTerm (d e:PR k)(n:Nat):PR k:=two (sourceGroundTermPR n) d e

theorem groundedSubBodyDirect (d e:PR k)(n:Nat)(v:Fin k→M):eval (groundedSubBody d e n) v=sourceGroundBody n (eval d v) (eval e v):=by unfold groundedSubBody sourceGroundBody;rw [twoE]
theorem groundedSubTermDirect (d e:PR k)(n:Nat)(v:Fin k→M):eval (groundedSubTerm d e n) v=sourceGroundTerm n (eval d v) (eval e v):=by unfold groundedSubTerm sourceGroundTerm;rw [twoE]
theorem sourceArgDirect (d:PR k)(n:Nat)(v:Fin k→M):eval (sourceArg d n) v=sourceField n (eval d v):=by unfold sourceArg sourceField;rw [oneE]

/-- Actual grounded tag7 source program, output consisting of the
explicit numerical mate witness and paired Tait code. -/
def groundedAllElimState (d f e w:PR k):PR k:=
  let x:=sourceArg d 0;let p:=groundedSubBody d e 2;let t:=groundedSubTerm d e 1
  let endWord:=groundedSourceEnd f e w
  Aperture.Code.pair (allElimMateCore x p t e) (allElimPrefixCore x p t endWord e)

theorem acceptedGroundedAllElimState (d f e w:PR k)(v:Fin k→M)(h:VProof (eval d v) (eval f v))(tag:F (G (eval d v))=lit 7):
    pairedValid (eval (groundedAllElimState d f e w) v):=by
  obtain ⟨ht,hp,tv,tc,_,shape⟩:=acceptedAllElimGroundedMachine (eval d v) (eval f v) (eval e v) h tag
  let X:=sourceArg d 0;let P:=groundedSubBody d e 2;let T:=groundedSubTerm d e 1
  have pv:at1 formHeightPR (eval P v)≠Z:=by unfold P;rw [groundedSubBodyDirect,sourceGroundBodyRead];exact groundExceptValid _ _ _ ((vFormIff _).mp hp).2 _
  have tv':at1 termHeightPR (eval T v)≠Z:=by unfold T;rw [groundedSubTermDirect];exact tv
  have tc':∀y:M,at2 varPR (eval T v) y=Z:=by intro y;unfold T;rw [groundedSubTermDirect];exact tc y
  unfold groundedAllElimState pairedValid
  rw [pairE,fstPair,sndPair,mateRealizesExact]
  exact allElimPrefixCoreMate X P T _ e v pv tv' tc'

/-- The actual grounded source root has the exact substitution form
and the concrete retained prefix principals. -/
theorem groundedAllElimPrefixPrincipals (d f e w:PR k)(v:Fin k→M)(h:VProof (eval d v) (eval f v))(tag:F (G (eval d v))=lit 7):
    let x:=eval (sourceArg d 0) v
    let p:=eval (groundedSubBody d e 2) v
    let t:=eval (groundedSubTerm d e 1) v
    let endWord:=eval (groundedSourceEnd f e w) v
    member (rawPos (impN (allN x p) (substN p x t))) endWord∧
    member (rawNeg (allN x p)) (disjExtend (impN (allN x p) (substN p x t)) endWord):=by
  obtain ⟨ht,hp,tv,tc,_,shape⟩:=acceptedAllElimGroundedMachine (eval d v) (eval f v) (eval e v) h tag
  rw [sourceArgDirect,groundedSubBodyDirect,groundedSubTermDirect,groundedSourceEndRead,shape]
  exact allElimPrefixRules _ _ _ _ (memberHead _ _)

/-- Actual grounded tag9 dispatch: tag 1 carries an explicit paired
state; tag 0 carries the actual true negative equality literal and
its retained side sequent. -/
def groundedEqSubstState (d f e w:PR k):PR k:=
  let x:=sourceArg d 0;let p:=groundedSubBody d e 3
  let t:=groundedSubTerm d e 1;let u:=groundedSubTerm d e 2
  let endWord:=groundedSourceEnd f e w
  eqIf (two termEvalPR t e) (two termEvalPR u e)
    (Aperture.Code.pair (constant 1) (Aperture.Code.pair (eqSubstMateCore x p t u) (eqSubstPairCore x p t u endWord)))
    (Aperture.Code.pair .zero (Aperture.Code.pair (negativePR (PALogic.Spec.PA.Certificate.NumericalCheck.eq t u)) (eqSubstPrefixWord x p t u endWord)))

theorem acceptedGroundedEqSubstState (d f e w:PR k)(v:Fin k→M)(h:VProof (eval d v) (eval f v))(tag:F (G (eval d v))=lit 9):
    let z:=eval (groundedEqSubstState d f e w) v
    (F z=O∧pairedValid (G z))∨
    (F z=Z∧member (F (G z)) (G (G z))∧F (F (G z))=O∧¬atomTruth (G (F (G z))) (eval e v)):=by
  obtain ⟨ht,hu,hp,tv,uv,tc,uc,_,_,shape⟩:=acceptedEqSubstGroundedMachine (eval d v) (eval f v) (eval e v) h tag
  let X:=sourceArg d 0;let P:=groundedSubBody d e 3;let T:=groundedSubTerm d e 1;let U:=groundedSubTerm d e 2
  have pv:at1 formHeightPR (eval P v)≠Z:=by unfold P;rw [groundedSubBodyDirect,sourceGroundBodyRead];exact groundExceptValid _ _ _ ((vFormIff _).mp hp).2 _
  have tv':at1 termHeightPR (eval T v)≠Z:=by unfold T;rw [groundedSubTermDirect];exact tv
  have uv':at1 termHeightPR (eval U v)≠Z:=by unfold U;rw [groundedSubTermDirect];exact uv
  have tc':∀y:M,at2 varPR (eval T v) y=Z:=by intro y;unfold T;rw [groundedSubTermDirect];exact tc y
  have uc':∀y:M,at2 varPR (eval U v) y=Z:=by intro y;unfold U;rw [groundedSubTermDirect];exact uc y
  unfold groundedEqSubstState
  simp only [eqIfE',twoE,pairE,constE,Equations.zero]
  by_cases same:at2 termEvalPR (eval T v) (eval e v)=at2 termEvalPR (eval U v) (eval e v)
  · rw [ite_eq_left same,fstPair,sndPair];refine .inl ⟨rfl,?_⟩
    unfold pairedValid;rw [fstPair,sndPair,mateRealizesExact]
    exact eqSubstPairCoreMate X P T U _ e v pv tv' uv' tc' uc' same
  · rw [ite_eq_right same,fstPair,sndPair,fstPair,sndPair];refine .inr ⟨rfl,?_⟩
    have L:eval (negativePR (PALogic.Spec.PA.Certificate.NumericalCheck.eq T U)) v=rawNeg (eqN (eval T v) (eval U v)):=by unfold negativePR PALogic.Spec.PA.Certificate.NumericalCheck.eq;rw [pairE,constE,binModel];rfl
    rw [L,rawNeg,fstPair,sndPair]
    obtain ⟨h1,h2⟩:=eqSubstFalseLiteral X P T U _ e v same
    exact ⟨h1,rfl,h2⟩

/-- Both actual ground equality-substitution prefix principals occur in
the retained original grounded source end-sequent. -/
theorem groundedEqSubstPrefixPrincipals (d f e w:PR k)(v:Fin k→M)(h:VProof (eval d v) (eval f v))(tag:F (G (eval d v))=lit 9):
    let x:=eval (sourceArg d 0) v
    let p:=eval (groundedSubBody d e 3) v
    let t:=eval (groundedSubTerm d e 1) v
    let u:=eval (groundedSubTerm d e 2) v
    let endWord:=eval (groundedSourceEnd f e w) v
    let root:=impN (eqN t u) (impN (substN p x t) (substN p x u))
    member (rawPos root) endWord∧member (rawPos (impN (substN p x t) (substN p x u))) (disjExtend root endWord):=by
  obtain ⟨ht,hu,hp,tv,uv,tc,uc,_,_,shape⟩:=acceptedEqSubstGroundedMachine (eval d v) (eval f v) (eval e v) h tag
  rw [sourceArgDirect,groundedSubBodyDirect,groundedSubTermDirect,groundedSubTermDirect,groundedSourceEndRead,shape]
  refine ⟨memberHead _ _,?_⟩;rw [disjExtendImp];exact memberTail _ _ _ (memberHead _ _)

/-- Actual original tag7 and tag9 complete finite grounded proof output.
The two programs print the signed arithmetic terminal and its retained
sequent; the equality case uses the actual PR tag dispatch. -/
def groundedAllElimProof (d f e w replies:PR k):PR k:=pairedProofOutput (groundedAllElimState d f e w) replies e

def groundedEqSubstProof (d f e w replies:PR k):PR k:=
  let z:=groundedEqSubstState d f e w
  chooseZero (one first z) (one second z) (pairedProofOutput (one second z) replies e)

theorem acceptedGroundedAllElimProof (d f e w replies:PR k)(v:Fin k→M)(h:VProof (eval d v) (eval f v))(tag:F (G (eval d v))=lit 7):
    terminalAtom (eval (groundedAllElimProof d f e w replies) v) (eval e v):=
  pairedProofOutputValid _ _ _ _ (acceptedGroundedAllElimState d f e w v h tag)

theorem acceptedGroundedEqSubstProof (d f e w replies:PR k)(v:Fin k→M)(h:VProof (eval d v) (eval f v))(tag:F (G (eval d v))=lit 9):
    terminalAtom (eval (groundedEqSubstProof d f e w replies) v) (eval e v):=by
  let z:=groundedEqSubstState d f e w
  rcases acceptedGroundedEqSubstState d f e w v h tag with ⟨hz,hv⟩|⟨hz,hm,hs,ht⟩
  · unfold groundedEqSubstProof
    rw [chooseE,oneE,fE]
    change terminalAtom (cond (F (eval z v)) (eval (one second z) v) (eval (pairedProofOutput (one second z) replies e) v)) (eval e v)
    rw [condNZ (show F (eval z v)≠Z from by rw [hz];exact Equations.nz _)]
    apply pairedProofOutputValid
    rw [oneE,gE];exact hv
  · unfold groundedEqSubstProof
    rw [chooseE,oneE,fE]
    change terminalAtom (cond (F (eval z v)) (eval (one second z) v) (eval (pairedProofOutput (one second z) replies e) v)) (eval e v)
    rw [hz,condZ,oneE,gE]
    have e0:F (G (eval z v))=rawNeg (eqN (eval (groundedSubTerm d e 1) v) (eval (groundedSubTerm d e 2) v)):=by
      unfold z groundedEqSubstState
      unfold groundedEqSubstState at hz
      simp only [eqIfE',twoE,pairE,constE,Equations.zero] at hz ⊢
      split at hz
      · rw [fstPair] at hz;exact False.elim (Equations.nz _ hz)
      · rename_i H;rw [ite_eq_right H,sndPair,fstPair]
        unfold negativePR PALogic.Spec.PA.Certificate.NumericalCheck.eq
        rw [pairE,constE,binModel];rfl
    refine ⟨hm,?_,.inr ⟨hs,ht⟩⟩
    rw [e0,rawNeg,sndPair,eqN,fstPair];exact .inl rfl
#print axioms acceptedGroundedAllElimProof
#print axioms acceptedGroundedEqSubstProof
#print axioms acceptedGroundedAllElimState
#print axioms acceptedGroundedEqSubstState
#print axioms groundedAllElimPrefixPrincipals
#print axioms groundedEqSubstPrefixPrincipals
end PALogic.Spec.PA.Signed.PairedIdentity
