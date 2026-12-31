import OrdinalAnalysisAdaptersOrbitPositions436.CollapseFundamental
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open Aperture.Batch (decoded encoded)

abbrev prependIndex (I:Index):Index:=sumIndex oneIndex I
def newBottom:Nat:=enc 0 0
def shiftTag (I:Index)(a:Nat):Nat:=if a=I.bottom then enc 0 1 else enc 1 a

theorem newBottomValid (I:Index):(prependIndex I).valid newBottom=true:=by simp [prependIndex,sumIndex,newBottom,decoded,oneIndex]

theorem shiftValid {I:Index}{a:Nat}(ha:I.valid a=true):
    (prependIndex I).valid (shiftTag I a)=true:=by
  by_cases h:a=I.bottom <;>simp [shiftTag,h,prependIndex,sumIndex,decoded,oneIndex,ha]

theorem shiftBottom {I:Index}:shiftTag I I.bottom=enc 0 1:=by simp [shiftTag]

theorem newBottomBefore (I:Index)(a:Nat):(prependIndex I).before newBottom (shiftTag I a)=true:=by
  by_cases h:a=I.bottom <;>simp [prependIndex,sumIndex,newBottom,shiftTag,h,decoded,oneIndex]

theorem shiftNotBeforeBottom (I:Index)(a:Nat):(prependIndex I).before (shiftTag I a) newBottom=false:=by
  by_cases h:a=I.bottom <;>simp [prependIndex,sumIndex,newBottom,shiftTag,h,decoded,oneIndex]

theorem newBottomNotImage (I:Index)(a:Nat):newBottom≠shiftTag I a:=by
  intro h
  by_cases q:a=I.bottom
  · have r:=congrArg dec h
    simp [newBottom,shiftTag,q,decoded] at r
  · have r:=congrArg dec h
    simp [newBottom,shiftTag,q,decoded] at r

theorem shiftInj (I:Index){a b:Nat}(h:shiftTag I a=shiftTag I b):a=b:=by
  by_cases ha:a=I.bottom <;>by_cases hb:b=I.bottom
  · exact ha.trans hb.symm
  · have q:=congrArg dec h
    simp [shiftTag,ha,hb,decoded] at q
  · have q:=congrArg dec h
    simp [shiftTag,ha,hb,decoded] at q
  · have q:=congrArg dec h
    simpa [shiftTag,ha,hb,decoded] using q

theorem shiftBefore {I:Index}(C:CoherentTags I)(e:Encoding I){a b:Nat}
    (ha:I.valid a=true)(hb:I.valid b=true):
    (prependIndex I).before (shiftTag I a) (shiftTag I b)=I.before a b:=by
  by_cases ea:a=I.bottom <;>by_cases eb:b=I.bottom
  · subst a;subst b
    have h:I.before I.bottom I.bottom=false:=Bool.eq_false_iff.mpr (tagIrrefl e C.bottomValid)
    simp [shiftTag,prependIndex,sumIndex,decoded,oneIndex,h]
  · subst a
    have h:I.before I.bottom b=true:=(C.min b hb).resolve_left eb
    simp [shiftTag,prependIndex,sumIndex,decoded,eb,h]
  · subst b
    have h:I.before I.bottom a=true:=(C.min a ha).resolve_left ea
    have h':I.before a I.bottom=false:=Bool.eq_false_iff.mpr (tagAsymm e C.bottomValid ha h)
    simp [shiftTag,prependIndex,sumIndex,decoded,ea,h']
  · simp [shiftTag,prependIndex,sumIndex,decoded,ea,eb]

theorem shiftTagLe {I:Index}(C:CoherentTags I)(e:Encoding I){a b:Nat}
    (ha:I.valid a=true)(hb:I.valid b=true)(h:TagLe I a b):
    TagLe (prependIndex I) (shiftTag I a) (shiftTag I b):=by
  rcases h with rfl|h
  · exact .inl rfl
  · exact .inr (by rw [shiftBefore C e ha hb,h])

theorem prependValidCases {I:Index}(C:CoherentTags I)(n:Nat)
    (h:(prependIndex I).valid n=true):
    n=newBottom∨∃ a,I.valid a=true∧n=shiftTag I a:=by
  rcases sumValidCases h with ⟨h0,hv⟩|⟨h1,hv,hne⟩
  · have hle:(dec n).2≤1:=by simpa [oneIndex] using hv
    have heq:(dec n).2=0∨(dec n).2=1:=by omega
    rcases heq with h|h
    · refine .inl ?_
      calc n = enc (dec n).1 (dec n).2 := (encoded n).symm
           _ = newBottom := by rw [h0,h];rfl
    · refine .inr ⟨I.bottom,C.bottomValid,?_⟩
      calc n = enc (dec n).1 (dec n).2 := (encoded n).symm
           _ = shiftTag I I.bottom := by rw [h0,h,shiftBottom]
  · refine .inr ⟨(dec n).2,hv,?_⟩
    calc n = enc (dec n).1 (dec n).2 := (encoded n).symm
         _ = shiftTag I (dec n).2 := by rw [h1,shiftTag,ite_eq_right hne]

def shiftCase (f:Nat→Nat):TagCase→TagCase
 | .zero=>.zero
 | .succ a=>.succ (f a)
 | .limit s=>.limit (fun n=>f (s n))

def prependKind {I:Index}(C:CoherentTags I)(n:Nat):TagCase:=
  if (dec n).1=0 then
    if (dec n).2=0 then .zero else .succ newBottom
  else shiftCase (shiftTag I) (C.kind (dec n).2)

theorem prependKindBottom {I:Index}(C:CoherentTags I):prependKind C newBottom=.zero:=by
  simp [prependKind,newBottom,decoded]
theorem prependKindSourceBottom {I:Index}(C:CoherentTags I):
    prependKind C (shiftTag I I.bottom)=.succ newBottom:=by
  simp [prependKind,shiftTag,decoded]
theorem prependKindImage {I:Index}(C:CoherentTags I){a:Nat}(h:a≠I.bottom):
    prependKind C (shiftTag I a)=shiftCase (shiftTag I) (C.kind a):=by
  simp [prependKind,shiftTag,h,decoded]

theorem shiftTagComp (I:Index):Computable (shiftTag I):=
  (ifComp (boolEqComp Computable.id (Computable.const I.bottom)) (Computable.const (enc 0 1))
    (encComp.comp (Computable.const 1) Computable.id)).of_eq
    (fun n=>by by_cases h:n=I.bottom <;>simp [h,shiftTag])

#print axioms shiftBefore
#print axioms prependValidCases
end NativeLongAsk.OrderSemantic.OrbitPosition
