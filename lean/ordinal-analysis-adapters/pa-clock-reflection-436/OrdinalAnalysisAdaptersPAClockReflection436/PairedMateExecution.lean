import OrdinalAnalysisAdaptersPAClockReflection436.PairedMateTerminal
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityExecution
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
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] logicalSizePR
/-- Terminal paired state is fixed by every branch input. -/
theorem pairNextStopped (p i:M)(h:F (pairRule p i)=Z):pairNext p i=p:=by
  unfold pairNext pairNextPR at2
  let v:=push p (push i Fin.elim0)
  change eval _ v=p
  have vp:eval (PR.proj 0) v=p:=by rw [Equations.proj];rfl
  have vr:eval (two pairRulePR (.proj 0) (.proj 1)) v=pairRule p i:=by rw [twoE,Equations.proj,Equations.proj];rfl
  rw [chooseE,oneE,fE,vr,h,condZ,vp]

theorem mateStopStable (d:MateData M)(p i j:M)(h:d.Realizes p)(stop:F (pairRule p i)=Z):F (pairRule p j)=Z∧pairNext p j=p∧mateUpdate d p j=d:=by
  obtain ⟨ph,shape,_,_⟩:=mateTerminal d p i Z h stop
  have noTag (k:Nat)(h0:k≠0)(h1:k≠1):F (plusM p)≠lit k:=by
    intro e;rcases shape with z|o
    · exact h0 (litInjective k 0 (e.symm.trans z))
    · exact h1 (litInjective k 1 (e.symm.trans o))
  have z:F (pairRule p j)=Z:=by rw [pairRulePos p j ph,principalPosLiteral _ _ (noTag 3 (by decide) (by decide)) (noTag 4 (by decide) (by decide)) (noTag 5 (by decide) (by decide)),fstZ]
  exact ⟨z,pairNextStopped p j z,by rw [mateUpdateRead,ite_eq_left ph]⟩

/-- A numerical pair of the mate witness and actual Tait state. This
is the exact QF invariant maintained by the bounded run. -/
def pairedValid (q:M):Prop:=(mateDecode (F q)).RealizesQF (G q)
def pairedCount (q:M):M:=pairCount (G q)
def pairedCountPR :PR 1:=one pairCountPR second

def pairedAdvancePR :PR 2:=
  let q:=PR.proj (0:Fin 2);let i:=PR.proj 1
  Aperture.Code.pair (three mateUpdatePR (one first q) (one second q) i) (two pairNextPR (one second q) i)
def pairedAdvance (q i:M):M:=at2 pairedAdvancePR q i

theorem pairedAdvanceRead (q i:M):pairedAdvance q i=pairN (mateUpdate (mateDecode (F q)) (G q) i).encode (pairNext (G q) i):=by
  unfold pairedAdvance pairedAdvancePR at2
  simp only [pairE,threeEActual,twoE,oneE,Equations.proj,fE,gE]
  change pairN (at3 mateUpdatePR (F q) (G q) i) (pairNext (G q) i)=_
  unfold mateUpdate;rw [mateEncodeDecode,mateEncodeDecode]

theorem pairedStart (d:MateData M)(p:M)(h:d.Realizes p):pairedValid (pairN d.encode p):=by unfold pairedValid;rw [fstPair,sndPair,mateDecodeEncode,mateRealizesExact];exact h

theorem pairedStep (q i:M)(h:pairedValid q):pairedValid (pairedAdvance q i)∧
    (F (pairRule (G q) i)=Z∨pairedCount (pairedAdvance q i)<ₚpairedCount q):=by
  let d:=mateDecode (F q);let p:=G q
  have hv:d.Realizes p:=(mateRealizesExact _ _).mp h
  rw [pairedAdvanceRead]
  unfold pairedValid pairedCount
  rw [fstPair,sndPair,mateDecodeEncode,mateRealizesExact]
  by_cases z:F (pairRule p i)=Z
  · obtain ⟨_,same,upd⟩:=mateStopStable d p i i hv z
    change (mateUpdate d p i).Realizes (pairNext p i)∧(F (pairRule p i)=Z∨pairCount (pairNext p i)<ₚpairCount p)
    rw [same,upd];exact ⟨hv,.inl z⟩
  · change (mateUpdate d p i).Realizes (pairNext p i)∧(F (pairRule p i)=Z∨pairCount (pairNext p i)<ₚpairCount p)
    rcases hv.2.2.2.2.2.1 with ph|ph
    · rw [mateUpdateRead,ite_eq_left ph];obtain ⟨v,lt⟩:=matePositive d p i hv ph z;exact ⟨v,.inr lt⟩
    · obtain ⟨v,lt⟩:=mateNegative d p i hv ph z;exact ⟨v,.inr lt⟩

theorem pairedStable (q i j:M)(h:pairedValid q)(z:F (pairRule (G q) i)=Z):
    F (pairRule (G q) j)=Z∧pairedAdvance q j=q:=by
  have hv: (mateDecode (F q)).Realizes (G q):=(mateRealizesExact _ _).mp h
  obtain ⟨z',same,upd⟩:=mateStopStable _ _ i j hv z
  refine ⟨z',?_⟩
  rw [pairedAdvanceRead,same,upd,mateEncodeDecode,decodePair]

def runPairedPR :PR 3:=.recN (.proj 0) (two pairedAdvancePR (.proj 0) (two wordGetDPR (.proj 1) (.proj 3)))
def runPaired (t q w:M):M:=at3 runPairedPR t q w

theorem runPairedZero (q w:M):runPaired Z q w=q:=by unfold runPaired runPairedPR at3;rw [Equations.recZ,Equations.proj];rfl
theorem runPairedSucc (t q w:M):runPaired (S t) q w=pairedAdvance (runPaired t q w) (at2 wordGetDPR t w):=by unfold runPaired runPairedPR at3;simp only [Equations.recS,twoE,Equations.proj];rfl

theorem runPairedValid (t q w:M)(h:pairedValid q):pairedValid (runPaired t q w):=by
  apply Model.induction (fun t=>pairedValid (runPaired t q w))
    (by unfold pairedValid mateDecode MateData.RealizesQF MateData.ValidQF MateData.pos MateData.neg substN sequentValid plusM minusM phM seqM replyM principalM rawPos rawNeg member runPaired;pra_matrix)
  · rw [runPairedZero];exact h
  · intro i ih;rw [runPairedSucc];exact (pairedStep _ _ ih).1

theorem pairedCountPositive (q:M)(h:pairedValid q):pairedCount q≠Z:=by
  have hv:(mateDecode (F q)).Realizes (G q):=(mateRealizesExact _ _).mp h
  have pos:at1 logicalSizePR (plusM (G q))≠Z:=by rw [hv.2.1];exact logicalSizePositive _ ((mateDecode (F q)).positiveValid hv.1)
  unfold pairedCount;rw [pairCountExact]
  by_cases ph:phM (G q)=Z
  · rw [ite_eq_left ph];exact Equations.nz _
  · rw [ite_eq_right ph];intro e
    have le:at1 logicalSizePR (plusM (G q))≤ₚZ:=e ▸ leParts _ (at1 logicalSizePR (plusM (G q)))
    rcases casesZS (at1 logicalSizePR (plusM (G q))) with z|⟨a,z⟩
    · contradiction
    · rw [z] at le;exact noSuccZ _ le

theorem runPairedLiveBound (t q w:M)(h:pairedValid q):
    F (pairRule (G (runPaired t q w)) Z)≠Z→pairedCount (runPaired t q w)⊕ₚt≤ₚpairedCount q:=by
  apply Model.induction (fun t=>F (pairRule (G (runPaired t q w)) Z)≠Z→pairedCount (runPaired t q w)⊕ₚt≤ₚpairedCount q)
    (by unfold pairRule runPaired pairedCount pairCount LEq;pra_matrix)
  · intro _;rw [runPairedZero,addZ];exact leR _
  · intro i ih live
    let p:=runPaired i q w;let r:=at2 wordGetDPR i w
    have hv:=runPairedValid i q w h
    have nz:F (pairRule (G p) r)≠Z:=by
      intro bad
      have same:pairedAdvance p r=p:=(pairedStable p r r hv bad).2
      rw [runPairedSucc] at live
      change F (pairRule (G (pairedAdvance p r)) Z)≠Z at live
      rw [same] at live;exact live (pairedStable p r Z hv bad).1
    have prior:F (pairRule (G p) Z)≠Z:=fun bad=>nz (pairedStable p Z r hv bad).1
    have lt:=((pairedStep p r hv).2).resolve_left nz
    have ll:=leAddRight lt i
    rw [addSucc] at ll
    rw [runPairedSucc,addS]
    exact leTrans ll (ih prior)

theorem pairedBoundedStop (q w:M)(h:pairedValid q):F (pairRule (G (runPaired (pairedCount q) q w)) Z)=Z:=by
  by_cases z:F (pairRule (G (runPaired (pairedCount q) q w)) Z)=Z
  · exact z
  · let p:=runPaired (pairedCount q) q w
    have he:pairedCount p⊕ₚpairedCount q≤ₚpairedCount q:=runPairedLiveBound (pairedCount q) q w h z
    have pos:pairedCount p≠Z:=pairedCountPositive _ (runPairedValid _ _ _ h)
    rcases casesZS (pairedCount p) with z|⟨a,z⟩
    · contradiction
    · rw [z,addSucc] at he
      exact False.elim (notLT _ (leTrans (leSucc (leParts' a (pairedCount q))) he))

/-- Every numerical reply word terminates within the initial finite
logical counter in a true literal of the actual paired Tait proof,
with explicit PR mate witness and QF induction. -/
theorem pairedExecution (q w e:M)(h:pairedValid q):
    let p:=runPaired (pairedCount q) q w
    pairedValid p∧member (pairTrueLiteral (G p) e) (seqM (G p))∧
    ((pairTrueLiteral (G p) e=rawPos (plusM (G p))∧atomTruth (plusM (G p)) e)∨
      (pairTrueLiteral (G p) e=rawNeg (minusM (G p))∧¬atomTruth (minusM (G p)) e)):=by
  dsimp only
  let p:=runPaired (pairedCount q) q w
  have hv:pairedValid p:=runPairedValid _ _ _ h
  have hr:(mateDecode (F p)).Realizes (G p):=(mateRealizesExact _ _).mp hv
  exact ⟨hv,(mateTerminal _ _ Z e hr (pairedBoundedStop _ _ h)).2.2⟩
#print axioms runPairedValid
#print axioms pairedBoundedStop
#print axioms pairedExecution
end PALogic.Spec.PA.Signed.PairedIdentity
