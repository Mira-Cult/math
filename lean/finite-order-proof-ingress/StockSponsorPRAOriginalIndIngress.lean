import StockSponsorPRAOriginalIndSelector
import StockD4InferChildEquation
import StockD4InferStrict
import StockD4NominalSourceLegal
import StockD4SourceRoofFactor
import StockD4CanonicalProjection

/-! The actual original retained Ind roof and signed ordinal-provider
ingress. The prefix comes from the original ordered guard roster.
These are encoded syntax/read facts, not arbitrary-model TreeSound. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.IndIngress
open Aperture.PRA
open Aperture.Code (two)
open StockSponsor.PRA
open Static.Occurrence (target inferAt)
open StockD4LeafInfer (firstArg)
open StockModelCutInference (seqM)
open StockD4OldRootSigned (rootG FmPR pMap nMap)
open StockD4SourceRoofFactor (parts posList negList neg_cons)
open StockModelOrderedCat (size len_app size_cons size_zero lookupAfter)
open StockRawAppend (app)
open StockIndexedUnifiedPRRawPaintRows (mapVec)
open StockModelSourceGrammar (Parsed proof_node pickModel Slots exact_payload cannot_zero vec)
open StockSponsorSourceWordCheck (clauses)
open StockWordFields (nth)
open StockD4InferStrict (compare tag4)
open StockIndexedSourcePRInferTheory (theoryPR)
open StockIndexedSourcePRLift (fullLiftPR)
open StockIndexedSourcePRSubst (fullSubPR)

variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Historical original-source admission at the actual retained nominal
address, together with the exact original Ind opcode. This is not a
separately supplied successful theory result. -/
def IndSource (p c b : M) : Prop :=
  at1 StockD4NominalSourceLegal.valid (pairN p (pairN c b)) = O ∧ Aperture.PRA.head p = lit 25

theorem admittedIndFacts (p c b : M) (source : IndSource p c b) :
    Parsed .proof p ∧ Aperture.PRA.head p = lit 25 ∧
      at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z ∧
      at1 StockD4SourceLegal.scopeOk b = O ∧
      at1 StockD4NominalSourceLegal.nominalScope b = O := by
  obtain ⟨guarded,nominal⟩ := (StockD4NominalSourceLegal.actual p c b).mp source.1
  obtain ⟨parsedProof,inferred,legalScope⟩ := (StockD4SourceLegal.actual p c b).mp guarded
  exact ⟨parsedProof,source.2,inferred,legalScope,nominal⟩

theorem retainedIndRow (p c b : M) (source : IndSource p c b) :
    at1 inferAt.out.pr (pairN p (pairN c b)) = at2 (theoryPR fullLiftPR fullSubPR) p c := by
  have facts := admittedIndFacts p c b source
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ facts.1)
  rw [StockD4InferChildEquation.source p c b facts.1]
  unfold StockIndexedSourcePRInferAllHeads.localAll
  rw [compare _ 25 19 _ _ _ (tag4 p c _ _ 25 facts.2.1 nz),
    ite_eq_right (by decide : ¬ (25 : Nat) < 19),
    compare _ 25 23 _ _ _ (tag4 p c _ _ 25 facts.2.1 nz),
    ite_eq_right (by decide : ¬ (25 : Nat) < 23),
    twoE,Equations.proj,Equations.proj] <;> rfl

theorem originalIndInference (p c b : M) (source : IndSource p c b) :
    let a := firstArg p
    natGuard c = O ∧ matrixGuard a c = O ∧
      at1 inferAt.out.pr (pairN p (pairN c b)) = seqM Z (consN (rawIndFormula a) Z) := by
  intro a
  have facts := admittedIndFacts p c b source
  have nz : p ≠ Z := fun h => cannot_zero (h ▸ facts.1)
  have admitted := facts.2.2.1
  have row := (retainedIndRow p c b source).trans
    (actualIndLocal p c nz facts.2.1)
  by_cases nat : natGuard c = O
  · by_cases shape : matrixGuard (firstArg p) c = O
    · exact ⟨nat,shape,by simpa only [ite_eq_left nat,ite_eq_left shape] using row⟩
    · exact False.elim (admitted (by simpa only [ite_eq_left nat,ite_eq_right shape] using row))
  · exact False.elim (admitted (by simpa only [ite_eq_right nat] using row))

theorem originalIndOnlyMatrix (p c b : M) (source : IndSource p c b) :
    p = node1M 25 (firstArg p) ∧ Parsed .formula (firstArg p) := by
  have facts := admittedIndFacts p c b source
  have nz : p ≠ Z := fun e => cannot_zero (e ▸ facts.1)
  have tag : Aperture.PRA.head p = lit 25 := facts.2.1
  have grammar := (proof_node (Aperture.PRA.head p) (Aperture.PRA.tail p)).mp
    ((Aperture.PRA.StockPairRaw.cons_eta p nz).symm ▸ facts.1)
  have pick : pickModel (lit 25 : M) (clauses .proof) =
      some [.child .formula] := by
    simp (config := {decide := true}) only [clauses,pickModel,StockStackGo.lit_eq,ite_true,ite_false]
  rw [tag,pick] at grammar
  have exactSize : at1 StockIndexedUnifiedPRRawRoles.lenPR (Aperture.PRA.tail p) = lit 1 := grammar.1
  obtain ⟨as,shape,bytes⟩ := exact_payload 1 (Aperture.PRA.tail p) exactSize
  cases as with
  | nil => cases shape
  | cons a rest =>
    cases rest with
    | cons _ _ => simp at shape
    | nil =>
      have body : consN a Z = Aperture.PRA.tail p := bytes
      have origin : p = node1M 25 a := by
        rw [← Aperture.PRA.StockPairRaw.cons_eta p nz,tag,← body] <;> rfl
      have read : firstArg p = a := by
        rw [origin,firstArg,node1M]
        change fieldM (Aperture.PRA.tail (consN (lit 25) (consN a Z))) 0 = _
        rw [tailCons,fieldM_cons_zero]
      have allowed := grammar.2
      rw [← body] at allowed
      have given : Parsed .formula (nth (consN a Z) 0) := allowed.1
      have read0 : nth (consN a Z) 0 = a := headCons _ _
      rw [read0] at given
      rw [read]
      exact ⟨origin,given⟩

theorem exactOriginalIndRoof (p c b : M) (source : IndSource p c b) :
    let w := pairN p (pairN c b)
    let originally := at1 rootG w
    let principal := sNegM (at1 FmPR (pairN (rawIndFormula (firstArg p)) b))
    at1 target.out.pr w = app originally (consN principal Z) := by
  intro w originally principal
  have inferred := (originalIndInference p c b source).2.2
  rw [parts w Z (consN (rawIndFormula (firstArg p)) Z) inferred]
  have gone : posList Z w = Z := StockModelPackedMap.nil _ _
  have tail : negList Z w = Z := StockModelPackedMap.nil _ _
  rw [gone,neg_cons,tail,StockD4CanonicalProjection.app_right_nil] <;> rfl

theorem originalIndPrincipalSeat (p c b : M) (source : IndSource p c b) :
    let w := pairN p (pairN c b)
    let fromSource := at1 target.out.pr w
    let slot := size (at1 rootG w)
    let principal := sNegM (at1 FmPR (pairN (rawIndFormula (firstArg p)) b))
    size fromSource = S slot ∧ slot <ₚ size fromSource ∧
      valAtM slot fromSource = principal := by
  intro w fromSource slot principal
  have ordered : fromSource = app (at1 rootG w) (consN principal Z) :=
    exactOriginalIndRoof p c b source
  rw [ordered]
  have count : size (app (at1 rootG w) (consN principal Z)) = S slot := by
    rw [len_app,size_cons,size_zero,addS,addZ] <;> rfl
  refine ⟨count, by rw [count]; exact leR _,?_⟩
  change valAtM (size (at1 rootG w)) (app (at1 rootG w) (consN principal Z)) = _
  rw [← addZ (size (at1 rootG w)),lookupAfter,valAtM_cons_Z]

#print axioms retainedIndRow
#print axioms originalIndInference
#print axioms originalIndOnlyMatrix
#print axioms exactOriginalIndRoof
#print axioms originalIndPrincipalSeat
end StockSponsor.PRA.Delayed.IndIngress
