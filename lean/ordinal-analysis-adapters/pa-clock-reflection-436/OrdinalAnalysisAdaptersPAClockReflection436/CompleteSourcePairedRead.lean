import OrdinalAnalysisAdaptersPAClockReflection436.CompleteSourceCongruence
import OrdinalAnalysisAdaptersPAClockReflection436.SourceLeafCapCore
import OrdinalAnalysisAdaptersPAClockReflection436.PairedPrefixRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.CompleteSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

theorem pairedNodeRead {k:Nat}(s d:PR k)(v:Fin k→M):
    eval (pairedNode s d) v=nodeM (lit 7) (PairedProper.endM (eval s v)) (PairedProper.rankM (eval s v))
      Z Z (pairN (lit 11) (eval s v)) (eval d v) Z Z:=by
  unfold pairedNode; simp only [nodeExact,constE,oneE,Equations.zero,pairE];rfl
theorem pairedNodeExact (s d:M):pairedNodeM s d=nodeM (lit 7) (PairedProper.endM s) (PairedProper.rankM s)
      Z Z (pairN (lit 11) s) d Z Z:=by
  unfold pairedNodeM at2;rw [pairedNodeRead,Equations.proj,Equations.proj];rfl
theorem prefixNodeRead {k:Nat}(s d:PR k)(v:Fin k→M):
    eval (prefixNode s d) v=nodeM (lit 7) (PairedPrefix.endM (eval s v)) (PairedPrefix.rankM (eval s v))
      Z Z (pairN (lit 12) (eval s v)) (eval d v) Z Z:=by
  unfold prefixNode; simp only [nodeExact,constE,oneE,Equations.zero,pairE];rfl
theorem prefixNodeExact (s d:M):prefixNodeM s d=nodeM (lit 7) (PairedPrefix.endM s) (PairedPrefix.rankM s)
      Z Z (pairN (lit 12) s) d Z Z:=by
  unfold prefixNodeM at2;rw [prefixNodeRead,Equations.proj,Equations.proj];rfl

theorem pairedFields (s d:M):
    let p:=pairedNodeM s d
    at1 tag p=lit 7∧endM p=PairedProper.endM s∧ordM p=PairedProper.rankM s∧cutM p=Z∧accM p=Z∧
    SourceLeaf.familyM p=lit 11∧SourceLeaf.stateM p=s∧at1 auxP p=d:=by
  dsimp only
  have f:=nodeFields (lit 7:M) (PairedProper.endM s) (PairedProper.rankM s) Z Z (pairN (lit 11) s) d Z Z
  rw [←pairedNodeExact] at f
  obtain ⟨ht,he,ho,hc,ha,hp,hd,_,_⟩:=f
  have t:SourceLeaf.familyM (pairedNodeM s d)=lit 11:=by unfold SourceLeaf.familyM SourceLeaf.familyP at1;rw [oneE];change F (at1 dataP (pairedNodeM s d))=_;rw [hp,fstPair]
  have r:SourceLeaf.stateM (pairedNodeM s d)=s:=by unfold SourceLeaf.stateM SourceLeaf.stateP at1;rw [oneE];change G (at1 dataP (pairedNodeM s d))=_;rw [hp,sndPair]
  exact ⟨ht,he,ho,hc,ha,t,r,hd⟩

theorem prefixFields (s d:M):
    let p:=prefixNodeM s d
    at1 tag p=lit 7∧endM p=PairedPrefix.endM s∧ordM p=PairedPrefix.rankM s∧cutM p=Z∧accM p=Z∧
    SourceLeaf.familyM p=lit 12∧SourceLeaf.stateM p=s∧at1 auxP p=d:=by
  dsimp only
  have f:=nodeFields (lit 7:M) (PairedPrefix.endM s) (PairedPrefix.rankM s) Z Z (pairN (lit 12) s) d Z Z
  rw [←prefixNodeExact] at f
  obtain ⟨ht,he,ho,hc,ha,hp,hd,_,_⟩:=f
  have t:SourceLeaf.familyM (prefixNodeM s d)=lit 12:=by unfold SourceLeaf.familyM SourceLeaf.familyP at1;rw [oneE];change F (at1 dataP (prefixNodeM s d))=_;rw [hp,fstPair]
  have r:SourceLeaf.stateM (prefixNodeM s d)=s:=by unfold SourceLeaf.stateM SourceLeaf.stateP at1;rw [oneE];change G (at1 dataP (prefixNodeM s d))=_;rw [hp,sndPair]
  exact ⟨ht,he,ho,hc,ha,t,r,hd⟩

theorem pairedAdmitted (s d:M)(h:PairedProper.Valid s):at1 leafCheckPR (pairedNodeM s d)=O:=by
  let p:=pairedNodeM s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=pairedFields s d
  have one:at1 pairedCheckPR p=O:=by
    unfold pairedCheckPR at1
    rw [eqIfE',constE,ite_eq_left (show eval SourceLeaf.familyP (push p Fin.elim0)=lit 11 from ht),eqIfE',pairedNodeRead,Equations.proj]
    change (if nodeM (lit 7) (PairedProper.endM (SourceLeaf.stateM p)) (PairedProper.rankM (SourceLeaf.stateM p)) Z Z (pairN (lit 11) (SourceLeaf.stateM p)) (at1 auxP p) Z Z=p then _ else _)=O
    rw [hs,hd,←pairedNodeExact,ite_eq_left rfl,oneE]
    change at1 PairedProper.guardPR (SourceLeaf.stateM p)=O
    rw [hs];exact (PairedProper.guardExact _).mpr h
  unfold leafCheckPR at1
  rw [eqIfE',constE]
  split
  · rfl
  · rw [eqIfE',constE,ite_eq_left (show eval pairedCheckPR (push p Fin.elim0)=lit 1 from one)];rfl

theorem prefixAdmitted (s d:M)(h:PairedPrefix.Valid s d):at1 leafCheckPR (prefixNodeM s d)=O:=by
  let p:=prefixNodeM s d
  obtain ⟨_,_,_,_,_,ht,hs,hd⟩:=prefixFields s d
  have one:at1 prefixCheckPR p=O:=by
    unfold prefixCheckPR at1
    rw [eqIfE',constE,ite_eq_left (show eval SourceLeaf.familyP (push p Fin.elim0)=lit 12 from ht),eqIfE',prefixNodeRead,Equations.proj]
    change (if nodeM (lit 7) (PairedPrefix.endM (SourceLeaf.stateM p)) (PairedPrefix.rankM (SourceLeaf.stateM p)) Z Z (pairN (lit 12) (SourceLeaf.stateM p)) (at1 auxP p) Z Z=p then _ else _)=O
    rw [hs,hd,←prefixNodeExact,ite_eq_left rfl,twoE]
    change at2 PairedPrefix.guardPR (SourceLeaf.stateM p) (at1 auxP p)=O
    rw [hs,hd];exact (PairedPrefix.guardExact _ _).mpr h
  unfold leafCheckPR at1
  rw [eqIfE',constE]
  split
  · rfl
  · rw [eqIfE',constE]
    split
    · rfl
    · exact one

private theorem rankLargeOf (n:M)(h:lit 2≤ₚn):lessM (consN Z Z) (rank Z n)=O:=by
  have q:lessM (Identity.finiteOrdinal (O:M)) (Identity.finiteOrdinal n)=O:=Identity.finiteOrdinalStrict _ _ h
  rw [Identity.finiteOrdinalExact,Identity.finiteOrdinalExact] at q
  change lessM (copiesM (S Z:M) Z Z) (copiesM n Z Z)=O at q
  rw [copiesSucc,copiesZero] at q
  rw [rankZero];exact q

theorem pairedProper (s d:M)(h:PairedProper.Valid s):properCore leafCheckPR (pairedNodeM s d):=by
  have f:=pairedFields s d
  apply SourceLeaf.checkedLeafProper leafCheckPR _ f.1 (pairedAdmitted s d h)
  · rw [f.2.2.1];exact PairedProper.rankValid _
  · rw [f.2.2.1,PairedProper.rankExact];exact rankLargeOf _ (leTrans (leStep (lit 2:M)) (PairedProper.tailLarge s h))
  · exact .inl f.2.2.2.2.1

theorem prefixProper (s d:M)(h:PairedPrefix.Valid s d):properCore leafCheckPR (prefixNodeM s d):=by
  have f:=prefixFields s d
  apply SourceLeaf.checkedLeafProper leafCheckPR _ f.1 (prefixAdmitted s d h)
  · rw [f.2.2.1];exact PairedPrefix.rankValid _
  · rw [f.2.2.1,PairedPrefix.rankExact];exact rankLargeOf _ (PairedPrefix.tailLarge s d h)
  · exact .inl f.2.2.2.2.1
#print axioms pairedProper
#print axioms prefixProper
end PALogic.Spec.PA.Signed.Preproof.CompleteSource
