import OrdinalAnalysisAdaptersPAClockReflection436.FullSourceMacroCode
import OrdinalAnalysisAdaptersPAClockReflection436.UnifiedSourceAdmission
import OrdinalAnalysisAdaptersPAClockReflection436.ProperCoreMono
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Preproof.FullSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.MacroPrefix
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]
private theorem nL (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)

def macroIndex : SourceMacro→Nat
  | .k1=>5
  | .k2=>6
  | .k3=>7
  | .allDist=>8
  | .allVacuous=>9

theorem macroChoiceRead {k:Nat}(m:SourceMacro)(t:PR k)(f:Nat→SourceMacro→PR k)(z:PR k)(v:Fin k→M)
    (h:eval t v=lit (macroIndex m)):
    eval (macroChoice t f z) v=eval (f (macroIndex m) m) v:=by
  unfold macroChoice
  rw [UnifiedSource.switchRead,h]
  cases m <;> simp [macros,macroIndex,List.find?,nL]

theorem macroChoiceOther {k:Nat}(t:PR k)(f:Nat→SourceMacro→PR k)(z:PR k)(v:Fin k→M)
    (h:∀ m:SourceMacro, eval t v≠lit (macroIndex m)):
    eval (macroChoice t f z) v=eval z v:=by
  unfold macroChoice
  rw [UnifiedSource.switchRead]
  simp [macros,List.find?,show eval t v≠lit 5 from h .k1,show eval t v≠lit 6 from h .k2,
    show eval t v≠lit 7 from h .k3,show eval t v≠lit 8 from h .allDist,show eval t v≠lit 9 from h .allVacuous]

theorem macroNodeRead {k:Nat}(t:Nat)(m:SourceMacro)(s d:PR k)(v:Fin k→M):
    eval (macroNode t m s d) v=nodeM (lit 7) (NormalizedMacro.endM m.rawFamily (eval s v))
      (NormalizedMacro.rankM m.rawFamily (eval s v)) Z Z (pairN (lit t) (eval s v)) (eval d v) Z Z:=by
  unfold macroNode
  simp only [nodeExact,constE,oneE,Equations.zero,pairE];rfl

theorem macroNodeExact (m:SourceMacro)(s d:M):macroNodeM (macroIndex m) m s d=
    nodeM (lit 7) (NormalizedMacro.endM m.rawFamily s) (NormalizedMacro.rankM m.rawFamily s)
      Z Z (pairN (lit (macroIndex m)) s) d Z Z:=by
  unfold macroNodeM macroNodePR at2;rw [macroNodeRead,Equations.proj,Equations.proj];rfl

theorem arithNodeRead {k:Nat}(s d:PR k)(v:Fin k→M):
    eval (arithNode s d) v=nodeM (lit 7) (Arithmetic.arithSeq (eval s v))
      (at1 Arithmetic.Proper.rankPR (eval s v)) Z Z (pairN (lit 10) (eval s v)) (eval d v) Z Z:=by
  unfold arithNode
  simp only [nodeExact,constE,oneE,Equations.zero,pairE];rfl

theorem arithNodeExact (s d:M):arithNodeM s d=nodeM (lit 7) (Arithmetic.arithSeq s)
      (at1 Arithmetic.Proper.rankPR s) Z Z (pairN (lit 10) s) d Z Z:=by
  unfold arithNodeM at2;rw [arithNodeRead,Equations.proj,Equations.proj];rfl

theorem oldAdmission (p:M)(h:at1 UnifiedSource.leafCheckPR p=O):at1 leafCheckPR p=O:=by
  unfold leafCheckPR at1
  rw [eqIfE',constE]
  exact ite_eq_left (show eval UnifiedSource.leafCheckPR (push p Fin.elim0)=lit 1 from h)

theorem oldCore (p:M)(h:properCore UnifiedSource.leafCheckPR p):properCore leafCheckPR p:=
  properCoreMono _ _ oldAdmission p h

theorem macroAdmission (p:M)(h:at1 macroCheckPR p=O):at1 leafCheckPR p=O:=by
  unfold leafCheckPR at1
  rw [eqIfE',constE]
  split
  · rfl
  · rw [eqIfE',constE,ite_eq_left (show eval macroCheckPR (push p Fin.elim0)=lit 1 from h)];rfl

theorem arithAdmission (p:M)(h:at1 arithCheckPR p=O):at1 leafCheckPR p=O:=by
  unfold leafCheckPR at1
  rw [eqIfE',constE]
  split
  · rfl
  · rw [eqIfE',constE]
    split
    · rfl
    · exact h

theorem macroAdmitted (m:SourceMacro)(s d:M)(h:NormalizedMacro.Valid m.rawFamily s):
    at1 leafCheckPR (macroNodeM (macroIndex m) m s d)=O:=by
  apply macroAdmission
  let p:=macroNodeM (macroIndex m) m s d
  have fields:=nodeFields (lit 7:M) (NormalizedMacro.endM m.rawFamily s) (NormalizedMacro.rankM m.rawFamily s)
    Z Z (pairN (lit (macroIndex m)) s) d Z Z
  rw [←macroNodeExact] at fields
  obtain ⟨_,_,_,_,_,hp,hd,_,_⟩:=fields
  have ht:SourceLeaf.familyM p=lit (macroIndex m):=by unfold SourceLeaf.familyM SourceLeaf.familyP at1;rw [oneE];change F (at1 dataP p)=_;rw [hp,fstPair]
  have hs:SourceLeaf.stateM p=s:=by unfold SourceLeaf.stateM SourceLeaf.stateP at1;rw [oneE];change G (at1 dataP p)=_;rw [hp,sndPair]
  unfold macroCheckPR at1
  rw [macroChoiceRead m]
  · rw [eqIfE',macroNodeRead,Equations.proj]
    change (if nodeM (lit 7) (NormalizedMacro.endM m.rawFamily (SourceLeaf.stateM p)) (NormalizedMacro.rankM m.rawFamily (SourceLeaf.stateM p)) Z Z
      (pairN (lit (macroIndex m)) (SourceLeaf.stateM p)) (at1 auxP p) Z Z=p then _ else _)=O
    rw [hs,hd,←macroNodeExact,ite_eq_left rfl,oneE]
    change at1 (NormalizedMacro.guardPR m.rawFamily) (SourceLeaf.stateM p)=O
    rw [hs];exact (NormalizedMacro.guardExact _ _).mpr h
  · exact ht

theorem arithAdmitted (s d:M)(h:Arithmetic.Proper.Guard s):at1 leafCheckPR (arithNodeM s d)=O:=by
  apply arithAdmission
  let p:=arithNodeM s d
  have fields:=nodeFields (lit 7:M) (Arithmetic.arithSeq s) (at1 Arithmetic.Proper.rankPR s) Z Z (pairN (lit 10) s) d Z Z
  rw [←arithNodeExact] at fields
  obtain ⟨_,_,_,_,_,hp,hd,_,_⟩:=fields
  have ht:SourceLeaf.familyM p=lit 10:=by unfold SourceLeaf.familyM SourceLeaf.familyP at1;rw [oneE];change F (at1 dataP p)=_;rw [hp,fstPair]
  have hs:SourceLeaf.stateM p=s:=by unfold SourceLeaf.stateM SourceLeaf.stateP at1;rw [oneE];change G (at1 dataP p)=_;rw [hp,sndPair]
  unfold arithCheckPR at1
  rw [eqIfE',constE,ite_eq_left (show eval SourceLeaf.familyP (push p Fin.elim0)=lit 10 from ht),eqIfE',arithNodeRead,Equations.proj]
  change (if nodeM (lit 7) (Arithmetic.arithSeq (SourceLeaf.stateM p)) (at1 Arithmetic.Proper.rankPR (SourceLeaf.stateM p)) Z Z
      (pairN (lit 10) (SourceLeaf.stateM p)) (at1 auxP p) Z Z=p then _ else _)=O
  rw [hs,hd,←arithNodeExact,ite_eq_left rfl,oneE]
  change at1 Arithmetic.Proper.guardPR (SourceLeaf.stateM p)=O
  rw [hs];exact (Arithmetic.Proper.guardExact _).mpr h

theorem arithProper (s d:M)(h:Arithmetic.Proper.Guard s):properCore leafCheckPR (arithNodeM s d):=by
  rw [arithNodeExact]
  apply SourceLeaf.checkedLeafProper leafCheckPR _
  · exact (nodeFields (lit 7:M) (Arithmetic.arithSeq s) (at1 Arithmetic.Proper.rankPR s) Z Z (pairN (lit 10) s) d Z Z).1
  · rw [←arithNodeExact];exact arithAdmitted s d h
  · rw [(nodeFields (lit 7:M) (Arithmetic.arithSeq s) (at1 Arithmetic.Proper.rankPR s) Z Z (pairN (lit 10) s) d Z Z).2.2.1];exact Arithmetic.Proper.rankValid s
  · rw [(nodeFields (lit 7:M) (Arithmetic.arithSeq s) (at1 Arithmetic.Proper.rankPR s) Z Z (pairN (lit 10) s) d Z Z).2.2.1];exact Arithmetic.Proper.rankLarge s h.1
  · exact .inl (nodeFields (lit 7:M) (Arithmetic.arithSeq s) (at1 Arithmetic.Proper.rankPR s) Z Z (pairN (lit 10) s) d Z Z).2.2.2.2.1

#print axioms oldCore
#print axioms macroAdmitted
#print axioms arithProper
end PALogic.Spec.PA.Signed.Preproof.FullSource
