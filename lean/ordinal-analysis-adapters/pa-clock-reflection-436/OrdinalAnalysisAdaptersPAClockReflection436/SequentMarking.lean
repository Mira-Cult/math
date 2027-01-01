import OrdinalAnalysisAdaptersPAClockReflection436.PreproofElementaryStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Finite conjunction of a supplied literal numerical formula mark.
For bad-sequent traversal a mark means that a literal has been judged
false by the selected numerical truth/receipt predicate. -/
def markedStep (Q:PR 1):PR 2 :=
  let w:=PR.proj (0:Fin 2)
  chooseZero w (constant 1)
    (eqIf (one Q (hd w)) (constant 1) (lookupPrev (.proj 1) w (tl w)) .zero)
def markedPR (Q:PR 1):PR 1:=coursePR (markedStep Q)
def marked (Q:PR 1)(w:M):Prop:=at1 (markedPR Q) w=O
theorem markedZero (Q:PR 1):marked Q (Z:M) := by
  unfold marked markedPR
  rw [courseExact]
  unfold at2 markedStep
  rw [chooseE,Equations.proj]
  change cond Z _ _=O
  rw [condZ,constE];rfl
theorem markedCons (Q:PR 1)(a r:M):marked Q (consN a r)↔at1 Q a=O∧marked Q r := by
  unfold marked markedPR
  rw [courseExact]
  let w:=consN a r
  let v:=push w (push (at1 (tablePR (markedStep Q)) w) Fin.elim0)
  change eval (markedStep Q) v=O↔_
  unfold markedStep
  rw [chooseE,Equations.proj]
  change cond w _ _=O↔_
  rw [condNZ (show w≠Z from Equations.nz _),eqIfE',oneE,headE,Equations.proj,constE]
  change (if at1 Q (head w)=O then _ else _)=O↔_
  rw [headCons]
  have le:eval (lookupPrev (.proj 1) (.proj 0) (tl (.proj 0))) v=at1 (coursePR (markedStep Q)) r := by
    rw [lookupValue _ _ _ _ (markedStep Q)]
    · rw [tailE,Equations.proj];change at1 (coursePR (markedStep Q)) (tail w)=_;rw [tailCons]
    · rw [Equations.proj,Equations.proj];rfl
    · simp only [tailE,Equations.proj];change tail w<ₚw;rw [tailCons];exact consGrows _ _
  rw [le,Equations.zero]
  by_cases h:at1 Q a=O <;> simp [h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm] <;> rfl

def markAppendCheck (Q:PR 1):PR 2:=
  eqIf (one (markedPR Q) (two appendPR (.proj 0) (.proj 1))) (constant 1)
    (eqIf (one (markedPR Q) (.proj 0)) (constant 1)
      (eqIf (one (markedPR Q) (.proj 1)) (constant 1) (constant 1) .zero) .zero)
    (constant 1)
theorem markAppendExact (Q:PR 1)(a b:M):at2 (markAppendCheck Q) a b=O↔marked Q (appendM a b)→marked Q a∧marked Q b := by
  unfold markAppendCheck at2
  simp only [eqIfE',oneE,twoE,Equations.proj,constE,Equations.zero]
  change (if marked Q (appendM a b) then if marked Q a then if marked Q b then O else Z else Z else O)=O↔_
  by_cases h:marked Q (appendM a b) <;> by_cases x:marked Q a <;> by_cases y:marked Q b <;> simp [h,x,y,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
theorem markedAppend (Q:PR 1)(a b:M)(h:marked Q (appendM a b)):marked Q a∧marked Q b := by
  apply (markAppendExact Q a b).mp _ h
  apply strongBool (markAppendCheck Q) b
  intro w ih
  apply (markAppendExact Q w b).mpr
  intro hw
  rcases splitWord w with hz|⟨e,r,hc⟩
  · rw [hz,appendZero] at hw;rw [hz];exact ⟨markedZero Q,hw⟩
  · rw [hc,appendCons] at hw
    have v:=(markedCons Q _ _).mp hw
    have z:=(markAppendExact Q r b).mp (ih r (hc ▸ consGrows e r)) v.2
    rw [hc];exact ⟨(markedCons _ _ _).mpr ⟨v.1,z.1⟩,z.2⟩

def markDeleteCheck (Q:PR 1):PR 2:=
  eqIf (one Q (.proj 1)) (constant 1)
    (eqIf (one (markedPR Q) (two deletePR (.proj 0) (.proj 1))) (constant 1)
      (eqIf (one (markedPR Q) (.proj 0)) (constant 1) (constant 1) .zero) (constant 1))
    (constant 1)
theorem markDeleteExact (Q:PR 1)(w a:M):at2 (markDeleteCheck Q) w a=O↔at1 Q a=O→marked Q (deleteM a w)→marked Q w := by
  unfold markDeleteCheck at2
  simp only [eqIfE',oneE,twoE,Equations.proj,constE,Equations.zero]
  change (if at1 Q a=O then if marked Q (deleteM a w) then if marked Q w then O else Z else O else O)=O↔_
  by_cases h:at1 Q a=O <;> by_cases x:marked Q (deleteM a w) <;> by_cases y:marked Q w <;> simp [h,x,y,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
theorem markedRestore (Q:PR 1)(w a:M)(ha:at1 Q a=O)(hw:marked Q (deleteM a w)):marked Q w := by
  apply (markDeleteExact Q w a).mp _ ha hw
  apply strongBool (markDeleteCheck Q) a
  intro v ih
  apply (markDeleteExact Q v a).mpr
  intro h q
  rcases splitWord v with hz|⟨e,r,hc⟩
  · rw [hz];exact markedZero Q
  · rw [hc,deleteCons] at q
    have hr:r<ₚv:=hc ▸ consGrows e r
    rw [hc]
    apply (markedCons _ _ _).mpr
    by_cases eq:e=a
    · rw [ite_eq_left eq] at q
      exact ⟨eq ▸ h,(markDeleteExact Q r a).mp (ih r hr) h q⟩
    · rw [ite_eq_right eq] at q
      have z:=(markedCons Q _ _).mp q
      exact ⟨z.1,(markDeleteExact Q r a).mp (ih r hr) h z.2⟩

open Preproof in
def chooseCutPR (Q:PR 1):PR 1:=
  eqIf (one Q (one flipPR dataP)) (constant 1) .zero (constant 1)
open Preproof in
theorem chooseCutExact (Q:PR 1)(p:M):at1 (chooseCutPR Q) p=if at1 Q (flipM (at1 dataP p))=O then Z else O := by
  unfold chooseCutPR at1
  simp only [eqIfE',oneE,Equations.zero,constE]
  rfl
open Preproof in
theorem cutMarkChildExact (Q:PR 1)(p:M)(h:metadataAccept p)(ht:at1 tag p=lit 3)
    (hp:marked Q (endM p))
    (pivot:(at1 Q (flipM (at1 dataP p))=O)∨at1 Q (at1 dataP p)=O):
    let c:=at2 elementaryChildPR p (at1 (chooseCutPR Q) p)
    marked Q (endM c)∧metadataAccept c∧lessM (ordM c) (ordM p)=O := by
  dsimp only
  rw [chooseCutExact]
  obtain ⟨_,_,_,eq⟩:=cutRead p h ht
  have e:endM p=appendM (deleteM (flipM (at1 dataP p)) (endM (at1 leftP p))) (deleteM (at1 dataP p) (endM (at1 rightP p))):=by
    nth_rewrite 1 [eq];exact (cutFields _ _ _).1
  rw [e] at hp
  have z:=markedAppend Q _ _ hp
  by_cases a:at1 Q (flipM (at1 dataP p))=O
  · rw [ite_eq_left a]
    refine ⟨?_,elementaryChildDescent _ _ h (.inr ht)⟩
    rw [elementaryChildExact,ite_eq_left (show (Z:M)=Z from rfl)]
    exact markedRestore Q _ _ a z.1
  · rw [ite_eq_right a]
    refine ⟨?_,elementaryChildDescent _ _ h (.inr ht)⟩
    rw [elementaryChildExact,ite_eq_right (show (O:M)≠Z from Equations.nz _)]
    exact markedRestore Q _ _ (pivot.resolve_left a) z.2
open Preproof in
theorem accMarkChild (Q:PR 1)(p:M)(h:metadataAccept p)(ht:at1 tag p=lit 2)
    (hp:marked Q (endM p)):
    let c:=at2 elementaryChildPR p Z
    marked Q (endM c)∧metadataAccept c∧lessM (ordM c) (ordM p)=O := by
  dsimp only
  refine ⟨?_,elementaryChildDescent _ _ h (.inl ⟨ht,rfl⟩)⟩
  rw [elementaryChildExact,ite_eq_left (show (Z:M)=Z from rfl)]
  obtain ⟨_,_,_,eq⟩:=accRead p h ht
  have e:endM p=if at1 dataP p=Z then endM (at1 leftP p) else consN (pairN (lit 3) (P (at1 dataP p))) (endM (at1 leftP p)) := by
    nth_rewrite 1 [eq]
    unfold accNodePR at3
    simp only [nodeExact,oneE,Equations.proj,constE,Equations.zero]
    rw [(nodeFields _ _ _ _ _ _ _ _ _).2.1]
    unfold accEndPR
    rw [chooseE,Equations.proj]
    change cond (at1 dataP p) _ _=_
    by_cases hz:at1 dataP p=Z
    · rw [hz,condZ,ite_eq_left (show (Z:M)=Z from rfl),oneE,Equations.proj];rfl
    · rw [condNZ hz,ite_eq_right hz,incE,pairE,absentPR,pairE,constE,oneE,predE,Equations.proj,oneE,Equations.proj];rfl
  rw [e] at hp
  by_cases hz:at1 dataP p=Z
  · rw [ite_eq_left hz] at hp;exact hp
  · rw [ite_eq_right hz] at hp;exact (markedCons _ _ _).mp hp |>.2
#print axioms accMarkChild
#print axioms cutMarkChildExact
#print axioms markedAppend
#print axioms markedRestore
end PALogic.Spec.PA.Signed
