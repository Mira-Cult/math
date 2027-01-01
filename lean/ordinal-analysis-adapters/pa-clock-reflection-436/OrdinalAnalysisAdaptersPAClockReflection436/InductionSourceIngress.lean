import OrdinalAnalysisAdaptersPAClockReflection436.InductionTemplateRank
import OrdinalAnalysisAdaptersPAClockReflection436.K1SourceIngress
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Induction
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
def axiomRaw (x a:M):M:=impN (instRaw x a Z) (impN (stepAllM x a) (allN x a))
/-- Literal accepted source induction ingress. Two positive
disjunction rules retain the original source side sequent. The
universal branch n initializes the finite actual induction template
at that n. -/
def inductionIngressPR :PR 2:=
  let s:=PR.proj (0:Fin 2)
  let d:=one first (one Preproof.dataP s)
  let x:=one (sourceFieldPR 0) d
  let a:=one second (one (sourceFieldPR 1) d)
  let w:=one Preproof.endP s
  let f:=one second (hd w)
  let inner:=one second (one second f)
  let w1:=two Identity.disjExtendPR f w
  let w2:=two Identity.disjExtendPR inner w1
  node .zero x a (.proj 1) w2
def inductionIngress (s n:M):M:=at2 inductionIngressPR s n
def firstPrefix (x a w:M):M:=consN (baseLit x a) (consN (rawPos (impN (stepAllM x a) (allN x a))) w)
def secondPrefix (x a w:M):M:=consN (stepLit x a) (consN (rawPos (allN x a)) (firstPrefix x a w))
theorem inductionIngressExact (s d x a n tail:M)
    (hd:at1 Preproof.dataP s=pairN d (G (at1 Preproof.dataP s)))
    (hx:sourceField 0 d=x)(ha:G (sourceField 1 d)=a)
    (endEq:Preproof.endM s=consN (rawPos (axiomRaw x a)) tail):
    inductionIngress s n=nodeM Z x a n (secondPrefix x a (Preproof.endM s)) := by
  have first:F (at1 Preproof.dataP s)=d:=by
    have z:=congrArg F hd;rw [fstPair] at z;exact z
  unfold inductionIngress inductionIngressPR at2
  simp only [nodeExact,Equations.zero,oneE,twoE,fE,gE,Equations.proj,headE]
  change nodeM Z (sourceField 0 (F (at1 Preproof.dataP s))) (G (sourceField 1 (F (at1 Preproof.dataP s)))) n
    (Identity.disjExtend (G (G (G (head (Preproof.endM s))))) (Identity.disjExtend (G (head (Preproof.endM s))) (Preproof.endM s)))=_
  rw [first,hx,ha,endEq,headCons,rawPos,sndPair]
  unfold axiomRaw
  rw [show G (impN (instRaw x a Z) (impN (stepAllM x a) (allN x a)))=
      pairN (instRaw x a Z) (impN (stepAllM x a) (allN x a)) from sndPair _ _,sndPair]
  rw [Identity.disjExtendImp,Identity.disjExtendImp]
  rfl
theorem inductionPrefixValid (x a n w:M)(ha:at1 formHeightPR a≠Z):Valid (nodeM Z x a n (secondPrefix x a w)) := by
  exact Valid.loop _ _ _ _ ha (memberTail _ _ _ (memberTail _ _ _ (memberHead _ _))) (memberHead _ _)

theorem finiteOrdinalBelowOmega (n:M):lessM (Identity.finiteOrdinal n) (consN (consN Z Z) Z)=O := by
  rw [Identity.finiteOrdinalExact]
  rcases casesZS n with z|⟨k,z⟩
  · rw [z,copiesZero];exact lessZeroLeft _ (Equations.nz _)
  · rw [z,copiesSucc]
    exact headLower _ _ _ _ (lessZeroLeft _ (Equations.nz _))
theorem finiteOrdinalBelowSeed (s r:M)(seed:Preproof.ordM s=copiesM (S r) (consN Z Z) Z)(p:M):
    lessM (ordinalM p) (Preproof.ordM s)=O := by
  rw [seed,ordinalExact,Identity.finiteOrdinalExact,copiesSucc]
  rcases casesZS (countM p) with z|⟨k,z⟩
  · rw [z,copiesZero];exact lessZeroLeft _ (Equations.nz _)
  · rw [z,copiesSucc];exact headLower _ _ _ _ (lessZeroLeft _ (Equations.nz _))

/-- Complete exact source induction axiom branch ingress for an
arbitrary accepted canonical PA numeric proof with tag 18. The actual
source seed is admitted, both finite disjunction introductions and
the universal premise preserve their side formulas, the branch is a
valid finite proof template, and its actual finite CNF label lies
strictly below omega and the seed. Cuts remain in the branch. -/
theorem acceptedInductionIngress (d f m k n:M)(h:VProof d f)(tag:F (G d)=lit 18):
    let s:=Preproof.at4 Preproof.seedPR d f m k
    let p:=inductionIngress s n
    let x:=sourceField 0 d
    let a:=G (sourceField 1 d)
    Preproof.metadataAccept s∧Valid p∧
    member (rawPos (axiomRaw x a)) (Preproof.endM s)∧
    member (rawPos (impN (stepAllM x a) (allN x a))) (firstPrefix x a (Preproof.endM s))∧
    member (rawPos (allN x a)) (secondPrefix x a (Preproof.endM s))∧
    endM p=consN (rawPos (instRaw x a n)) (secondPrefix x a (Preproof.endM s))∧
    lessM (ordinalM p) (consN (consN Z Z) Z)=O∧lessM (ordinalM p) (Preproof.ordM s)=O := by
  dsimp only
  let s:=Preproof.at4 Preproof.seedPR d f m k
  let x:=sourceField 0 d
  let a:=G (sourceField 1 d)
  let p:=inductionIngress s n
  have read:=acceptedInductionMachine d f h tag
  dsimp only at read
  have ha:at1 formHeightPR a≠Z:=((vFormIff _).mp read.1).2
  have fr:G f=axiomRaw x a:=by
    unfold axiomRaw
    rw [inductionBaseInstance,stepAllMExact]
    exact read.2.2.2.1
  have endEq:Preproof.endM s=consN (rawPos (axiomRaw x a)) (absentRangeM m):=by
    change Preproof.endM (Preproof.at4 Preproof.seedPR d f m k)=_
    rw [(Preproof.seedFields d f m k).1,fr];rfl
  have fld:=Preproof.nodeFields (Z:M) (consN (pairN Z (G f)) (absentRangeM m))
    (copiesM (S (F d⊕ₚF d)) (consN Z Z) Z) k Z (pairN d f) m Z Z
  rw [←Preproof.seedExact] at fld
  have hd:at1 Preproof.dataP s=pairN d (G (at1 Preproof.dataP s)):=by
    have eq:=fld.2.2.2.2.2.1
    change at1 Preproof.dataP s=pairN d f at eq
    rw [eq,sndPair]
  have pr:p=nodeM Z x a n (secondPrefix x a (Preproof.endM s)):=inductionIngressExact s d x a n (absentRangeM m) hd rfl rfl endEq
  refine ⟨Preproof.seedMetadataAccept d f m k h,by change Valid p;rw [pr];exact inductionPrefixValid x a n (Preproof.endM s) ha,?_,?_,?_,?_,?_,?_⟩
  · rw [endEq];exact memberHead _ _
  · exact memberTail _ _ _ (memberHead _ _)
  · exact memberTail _ _ _ (memberHead _ _)
  · change endM p=_
    rw [pr,endExact]
    obtain ⟨t,u,v,r,w⟩:=nodeFields (Z:M) x a n (secondPrefix x a (Preproof.endM s))
    rw [t,u,v,r,w,ite_eq_left (show (Z:M)=Z from rfl)]
  · rw [ordinalExact];exact finiteOrdinalBelowOmega _
  · exact finiteOrdinalBelowSeed s (F d⊕ₚF d) (Preproof.seedFields d f m k).2.1 p

#print axioms acceptedInductionIngress
end PALogic.Spec.PA.Signed.Induction
