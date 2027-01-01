import OrdinalAnalysisAdaptersPAClockReflection436.LogicalPreproofNodes
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
def branchOfPR : PR 2 :=
  let v:=two principalPR (.proj 0) (.proj 1)
  eqIf (one first v) (constant 1)
    (chooseZero (.proj 1) (one first (one second v)) (one second (one second v)))
    (one first (one second v))
def branchOf (B i:M):M:=at2 branchOfPR B i
theorem branchOfExact (B i:M):branchOf B i=
    if viewTag B i=O then if i=Z then viewLeft B i else viewRight B i else viewLeft B i := by
  unfold branchOf branchOfPR at2
  simp only [eqIfE',oneE,twoE,Equations.proj,fE,gE,constE]
  change (if viewTag B i=O then eval (chooseZero (.proj 1) _ _) _ else viewLeft B i)=_
  by_cases h:viewTag B i=O
  · rw [ite_eq_left h,ite_eq_left h,chooseE]
    simp only [oneE,twoE,Equations.proj,fE,gE]
    change cond i (viewLeft B i) (viewRight B i)=_
    by_cases z:i=Z
    · rw [z,condZ,ite_eq_left rfl]
    · rw [condNZ z,ite_eq_right z]
  · rw [ite_eq_right h,ite_eq_right h]

def inversionEndPR {k:Nat}(i B p:PR k):PR k :=
  let v:=two principalPR B i
  let br:=two branchOfPR B i
  let core:=inc (pair br (two deletePR (one endP p) B))
  eqIf (one first v) (constant 3) (inc (pair (absentPR i) core)) core

noncomputable def inversionEnd (i B w:M):M :=
  if viewTag B i=lit 3 then consN (pairN (lit 3) i) (consN (branchOf B i) (deleteM B w))
  else consN (branchOf B i) (deleteM B w)

def logicalInvertPR :PR 3 :=
  node (constant 4) (inversionEndPR (.proj 0) (.proj 1) (.proj 2))
    (one ordP (.proj 2)) (one cutP (.proj 2)) (constant 1)
    (.proj 1) (.proj 0) (.proj 2) .zero
def logicalInvert (i B p:M):M:=at3 logicalInvertPR i B p
theorem logicalInvertExact (i B p:M):logicalInvert i B p=
    nodeM (lit 4) (inversionEnd i B (endM p)) (ordM p) (cutM p) O B i p Z := by
  unfold logicalInvert logicalInvertPR inversionEndPR inversionEnd at3 absentPR
  simp only [nodeExact,constE,oneE,twoE,Equations.proj,eqIfE',incE,pairE,Equations.zero,fE]
  rfl
theorem logicalInvertFields (i B p:M):
    endM (logicalInvert i B p)=inversionEnd i B (endM p)∧
    ordM (logicalInvert i B p)=ordM p∧cutM (logicalInvert i B p)=cutM p∧accM (logicalInvert i B p)=O := by
  rw [logicalInvertExact]
  exact ⟨(nodeFields _ _ _ _ _ _ _ _ _).2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.2.1,(nodeFields _ _ _ _ _ _ _ _ _).2.2.2.2.1⟩

theorem inversionEndMember (i B w p:M):
    member p (inversionEnd i B w)↔
    (viewTag B i=lit 3∧p=pairN (lit 3) i)∨p=branchOf B i∨(member p w∧p≠B) := by
  unfold inversionEnd
  by_cases h:viewTag B i=lit 3
  · rw [ite_eq_left h,memberCons,memberCons,memberDelete]
    simp only [h,true_and]
    exact or_congr eq_comm (or_congr eq_comm Iff.rfl)
  · rw [ite_eq_right h,memberCons,memberDelete]
    simp only [h,false_and,false_or]
    exact or_congr eq_comm Iff.rfl

theorem inversionCommute (i B w child b:M)(h:unaryIntro b w child):
    unaryIntro b (inversionEnd i B w) (inversionEnd i B child) := by
  intro p hp
  rw [inversionEndMember] at hp
  apply (memberCons _ _ _).mpr
  rcases hp with e|e|⟨mem,ne⟩
  · exact .inr ((inversionEndMember _ _ _ _).mpr (.inl e))
  · exact .inr ((inversionEndMember _ _ _ _).mpr (.inr (.inl e)))
  · rcases (memberCons _ _ _).mp (h p mem) with e|q
    · exact .inl e
    · exact .inr ((inversionEndMember _ _ _ _).mpr (.inr (.inr ⟨q,ne⟩)))

/-- For a selected actual conjunct or universal branch, inversion
turns that principal inference into an accumulation/repetition edge.
All retained side copies of the principal are removed. -/
theorem inversionPrincipal (i B w child:M)
    (h:if viewTag B i=lit 3 then subSeq child (consN (pairN (lit 3) i) (consN (branchOf B i) w))
      else subSeq child (consN (branchOf B i) w)):
    subSeq (inversionEnd i B child) (inversionEnd i B w) := by
  intro p hp
  rw [inversionEndMember] at hp ⊢
  rcases hp with e|e|⟨mem,ne⟩
  · exact .inl e
  · exact .inr (.inl e)
  · by_cases tag:viewTag B i=lit 3
    · rw [ite_eq_left tag] at h
      have h':=h p mem
      rw [memberCons,memberCons] at h'
      rcases h' with e|e|q
      · exact .inl ⟨tag,e.symm⟩
      · exact .inr (.inl e.symm)
      · exact .inr (.inr ⟨q,ne⟩)
    · rw [ite_eq_right tag] at h
      rcases (memberCons _ _ _).mp (h p mem) with e|q
      · exact .inr (.inl e.symm)
      · exact .inr (.inr ⟨q,ne⟩)
#print axioms logicalInvertFields
#print axioms inversionEndMember
#print axioms inversionCommute
#print axioms inversionPrincipal
end PALogic.Spec.PA.Signed.Preproof
