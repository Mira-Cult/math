import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseRowLocal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Literal finite PR lookup in the independent occurrence table.
The index is a model number, not a host list lookup oracle. -/
def dispatch (field:Row→PR 2):List Row→PR 3
  | []=>.zero
  | r::rs=>eqIf (.proj 0) (constant r.label)
      (two (field r) (.proj 1) (.proj 2)) (dispatch field rs)
theorem dispatchCons (field:Row→PR 2)(r:Row)(rs:List Row)(j e i:M):
    at3 (dispatch field (r::rs)) j e i=
      if j=lit r.label then at2 (field r) e i else at3 (dispatch field rs) j e i:=by
  change eval (eqIf (.proj 0) (constant r.label) (two (field r) (.proj 1) (.proj 2)) (dispatch field rs)) (push j (push e (push i Fin.elim0)))=_
  simp only [eqIfE',Equations.proj,constE,twoE]
  rfl
theorem dispatchAt (field:Row→PR 2)(rs:List Row)(nd:(rs.map Row.label).Nodup)(r:Row)(hr:r∈rs)(e i:M):
    at3 (dispatch field rs) (lit r.label) e i=at2 (field r) e i:=by
  induction rs with
  |nil=>contradiction
  |cons a rs ih=>
    rw [dispatchCons]
    rcases List.mem_cons.mp hr with eq|mem
    · subst a;rw [ite_eq_left rfl]
    · have n:(rs.map Row.label).Nodup:=(List.nodup_cons.mp nd).2
      have ne:r.label≠a.label:=by
        intro eq
        have hh:r.label∈rs.map Row.label:=List.mem_map_of_mem mem
        rw [eq] at hh
        exact (List.nodup_cons.mp nd).1 hh
      rw [ite_eq_right (show (lit r.label:M)≠lit a.label from fun z=>ne (litInjective _ _ z)),ih n mem]
theorem dispatchAdmitted (field:Row→PR 2)(rs:List Row)(j e i:M)
    (h:at3 (dispatch field rs) j e i=O):
    ∃r∈rs,j=lit r.label∧at2 (field r) e i=O:=by
  induction rs with
  |nil=>
    unfold dispatch at3 at h
    rw [Equations.zero] at h
    exact False.elim (Equations.nz _ h.symm)
  |cons r rs ih=>
    rw [dispatchCons] at h
    by_cases eq:j=lit r.label
    · rw [ite_eq_left eq] at h
      exact ⟨r,List.mem_cons_self,eq,h⟩
    · rw [ite_eq_right eq] at h
      obtain ⟨q,hq,e,qv⟩:=ih h
      exact ⟨q,List.mem_cons_of_mem _ hq,e,qv⟩

def guardField (r:Row):PR 2:=one r.plan.guard (.proj 0)
def litField (r:Row):PR 2:=one r.litPR (.proj 0)
def kindField (r:Row):PR 2:=constant r.plan.kind
def choiceField (r:Row):PR 2:=one r.plan.choosePR (.proj 0)
def nextField (r:Row):PR 2:=nextPR r.plan r.label
def onMarker (field:Row→PR 2)(rs:List Row):PR 1:=three (dispatch field rs) first second .zero
def markGuardPR (rs:List Row):PR 1:=onMarker guardField rs
def markLiteralPR (rs:List Row):PR 1:=onMarker litField rs
def markKindPR (rs:List Row):PR 1:=onMarker kindField rs
def markChoicePR (rs:List Row):PR 1:=onMarker choiceField rs
def markNextPR (rs:List Row):PR 2:=three (dispatch nextField rs) (one first (.proj 0)) (one second (.proj 0)) (.proj 1)
def mark (r:Row)(e:M):M:=pairN (lit r.label) e
theorem onMarkerExact (field:Row→PR 2)(rs:List Row)(m:M):
    at1 (onMarker field rs) m=at3 (dispatch field rs) (F m) (G m) Z:=by
  unfold onMarker at1
  rw [Aperture.PRA.Packed.Parametric.threeEActual,Equations.zero]
  rfl
theorem markNextExact (rs:List Row)(m i:M):
    at2 (markNextPR rs) m i=at3 (dispatch nextField rs) (F m) (G m) i:=by
  unfold markNextPR at2
  simp only [Aperture.PRA.Packed.Parametric.threeEActual,oneE,Equations.proj,fE,gE]
  rfl
theorem markGuardAt (rs:List Row)(nd:(rs.map Row.label).Nodup)(r:Row)(hr:r∈rs)(e:M):
    at1 (markGuardPR rs) (mark r e)=O↔Bad r.plan e:=by
  unfold markGuardPR mark
  rw [onMarkerExact,fstPair,sndPair,dispatchAt _ _ nd _ hr]
  unfold guardField at2 Bad at1
  rw [oneE,Equations.proj];rfl
theorem markLiteralAt (rs:List Row)(nd:(rs.map Row.label).Nodup)(r:Row)(hr:r∈rs)(e:M):
    at1 (markLiteralPR rs) (mark r e)=r.litM e:=by
  unfold markLiteralPR mark
  rw [onMarkerExact,fstPair,sndPair,dispatchAt _ _ nd _ hr]
  unfold litField at2 Row.litPR Row.litM
  rw [oneE,Equations.proj]
  exact signedGroundExact _ _ _
theorem markKindAt (rs:List Row)(nd:(rs.map Row.label).Nodup)(r:Row)(hr:r∈rs)(e:M):
    at1 (markKindPR rs) (mark r e)=lit r.plan.kind:=by
  unfold markKindPR mark
  rw [onMarkerExact,fstPair,sndPair,dispatchAt _ _ nd _ hr]
  exact constE _ _
theorem markChoiceAt (rs:List Row)(nd:(rs.map Row.label).Nodup)(r:Row)(hr:r∈rs)(e:M):
    at1 (markChoicePR rs) (mark r e)=at1 r.plan.choosePR e:=by
  unfold markChoicePR mark
  rw [onMarkerExact,fstPair,sndPair,dispatchAt _ _ nd _ hr]
  unfold choiceField at2
  rw [oneE,Equations.proj];rfl
theorem markAdmitted (rs:List Row)(m:M)(h:at1 (markGuardPR rs) m=O):
    ∃r∈rs,m=mark r (G m)∧Bad r.plan (G m):=by
  unfold markGuardPR at h
  rw [onMarkerExact] at h
  obtain ⟨r,hr,eq,h⟩:=dispatchAdmitted _ _ _ _ _ h
  refine ⟨r,hr,?_,?_⟩
  · unfold mark;rw [←eq,decodePair]
  · unfold guardField at2 at h
    rw [oneE,Equations.proj] at h
    exact h
/-- Exact numerical runtime transition of a valid graph-falsity marker.
If the current proof rule is conjunctive or universal, use its literal
selector; all other source proof branches are allowed. -/
theorem markTransition {s:Bool}{f:Form}(P:Plan s f)(off:Nat)(h:P.Correct)(m i:M)
    (guard:at1 (markGuardPR (rows P off)) m=O)
    (live:at1 (markKindPR (rows P off)) m≠Z)
    (choose:(at1 (markKindPR (rows P off)) m=lit 1∨at1 (markKindPR (rows P off)) m=lit 3)→
       i=at1 (markChoicePR (rows P off)) m):
    let m':=at2 (markNextPR (rows P off)) m i
    at1 (markGuardPR (rows P off)) m'=O∧
      childOf (at1 (markLiteralPR (rows P off)) m) i=at1 (markLiteralPR (rows P off)) m' := by
  dsimp only
  let rs:=rows P off
  have nd:(rs.map Row.label).Nodup:=by unfold rs;rw [rowLabels];exact List.nodup_range'
  obtain ⟨r,hr,eq,bad⟩:=markAdmitted rs m guard
  let e:=G m
  have hm:m=mark r e:=eq
  have ck:at1 (markKindPR rs) m=lit r.plan.kind:=by rw [hm,markKindAt _ nd _ hr]
  have cv:at1 (markChoicePR rs) m=at1 r.plan.choosePR e:=by rw [hm,markChoiceAt _ nd _ hr]
  have cl:at1 (markLiteralPR rs) m=r.litM e:=by rw [hm,markLiteralAt _ nd _ hr]
  have next:at2 (markNextPR rs) m i=at2 (nextPR r.plan r.label) e i:=by
    rw [hm,markNextExact];unfold mark;rw [fstPair,sndPair,dispatchAt _ _ nd _ hr];rfl
  obtain ⟨q,hq,u,step,qbad,principal⟩:=rowLocal r e i (allCorrect P off h _ hr) bad
    (fun z=>live (by rw [ck,z];rfl))
    (fun z=>by rw [←cv];apply choose;rcases z with z|z
               · exact .inl (ck.trans (congrArg lit z))
               · exact .inr (ck.trans (congrArg lit z)))
  have qmem:q∈rs:=allChildren P off _ hr _ hq
  have em:at2 (markNextPR rs) m i=mark q u:=next.trans step
  change at1 (markGuardPR rs) (at2 (markNextPR rs) m i)=O∧
    childOf (at1 (markLiteralPR rs) m) i=at1 (markLiteralPR rs) (at2 (markNextPR rs) m i)
  rw [em,markLiteralAt _ nd _ qmem,cl]
  exact ⟨(markGuardAt _ nd _ qmem _).mpr qbad,principal⟩
#print axioms markTransition
end PALogic.Spec.PA.Signed.FalsePlan
