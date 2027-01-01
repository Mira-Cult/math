import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMPGuard
import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMPRank
import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMPRule
import OrdinalAnalysisAdaptersPAClockReflection436.PreproofMetadata
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof.SourceLeaf
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
attribute [local irreducible] checkedPR
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]

/-- The actual source-frame family includes every original accepted
proof. Its next rule is dispatched by the original raw proof tag.
Internal MP stages and identity phases have separate source states.
The source rank convention is independent of that dispatch. -/
def familyP :PR 1:=one first dataP
def stateP :PR 1:=one second dataP
def familyM (p:M):M:=at1 familyP p
def stateM (p:M):M:=at1 stateP p
def budgetM (p:M):M:=at1 auxP p

def frameGuard :PR 2 :=
  let s:PR 2:=.proj 0
  let d:PR 2:=.proj 1
  eqIf (two checkedPR (one MP.proofP s) (one MP.formP s)) (constant 1)
    (ltIf d (one second (one MP.proofP s)) .zero (constant 1)) .zero

/-- Source frame rank is omega times 2h+1, the exact MP
source coefficient, not the historical metadata seed ordinal. -/
def frameRankPR :PR 1:=one NormalizedMP.rankPR (pair (constant 3) (.proj 0))
def leafEnd {k:Nat}(t s:PR k):PR k:=
  chooseZero t (one GroundedMP.frameEndPR s)
    (eqIf t (constant 1) (one GroundedMP.endPR s) (one NormalizedIdentity.endPR s))
def leafRank {k:Nat}(t s:PR k):PR k:=
  chooseZero t (one frameRankPR s)
    (eqIf t (constant 1) (one NormalizedMP.rankPR s) (one NormalizedIdentity.rankPR s))
def leafCut {k:Nat}(t d:PR k):PR k:=eqIf t (constant 2) .zero (syntaxBudgetPR d)
def leafNode {k:Nat}(t s d:PR k):PR k:=
  node (constant 7) (leafEnd t s) (leafRank t s) (leafCut t d) .zero (pair t s) d .zero .zero
def leafPR:PR 3:=leafNode (.proj 0) (.proj 1) (.proj 2)
def leafM (t s d:M):M:=at3 leafPR t s d

theorem threeExact {k:Nat}(p:PR 3)(a b c:PR k)(v:Fin k→M):
    eval (three p a b c) v=at3 p (eval a v) (eval b v) (eval c v) := by
  unfold three at3
  rw [Equations.comp];congr 1;funext i
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun j=>j.elim0) i) i) i <;> rfl

theorem nodeRead {k:Nat}(t s d:PR k)(v:Fin k→M):
    eval (leafNode t s d) v=leafM (eval t v) (eval s v) (eval d v) := by
  unfold leafNode leafM leafPR at3 leafEnd leafRank leafCut
  simp only [leafNode,leafEnd,leafRank,leafCut,nodeExact,chooseE,eqIfE',constE,oneE,Equations.zero,pairE,syntaxBudgetExact,Equations.proj]
  rfl

theorem frameGuardExact (p d:M):at2 frameGuard p d=O↔
    VProof (MP.proofM p) (MP.formM p)∧G (MP.proofM p)≤ₚd := by
  unfold frameGuard at2
  rw [eqIfE',constE,twoE]
  simp only [oneE,Equations.proj]
  change (if VProof (MP.proofM p) (MP.formM p) then _ else _)= (O:M)↔_
  by_cases h:VProof (MP.proofM p) (MP.formM p)
  · rw [ite_eq_left h]
    have ev:eval (one second (one MP.proofP (.proj 0))) (push p (push d Fin.elim0))=G (MP.proofM p):=by
      simp only [oneE,gE,Equations.proj];rfl
    by_cases lt:d<ₚG (MP.proofM p)
    · rw [ltIfYes _ _ _ _ _ (show eval (.proj 1 : PR 2) (push p (push d Fin.elim0))<ₚ_ by rw [Equations.proj,ev];exact lt),Equations.zero]
      exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun a=>False.elim (notLT _ (leTrans lt a.2))⟩
    · have le:G (MP.proofM p)≤ₚd:=(leOrLt _ _).resolve_right lt
      rw [ltIfNo _ _ _ _ _ (show eval (one second (one MP.proofP (.proj 0))) (push p (push d Fin.elim0))≤ₚeval (.proj 1 : PR 2) (push p (push d Fin.elim0)) by rw [ev,Equations.proj];exact le),constE]
      exact ⟨fun _=>⟨h,le⟩,fun _=>rfl⟩
  · rw [ite_eq_right h,Equations.zero]
    exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun v=>False.elim (h v.1)⟩

def FamilyGuard (t s d:M):Prop :=
  (t=Z∧VProof (MP.proofM s) (MP.formM s)∧G (MP.proofM s)≤ₚd)∨
  (t=O∧NormalizedMP.Guard s d∧MP.modeM s<ₚlit 3)∨
  (t=lit 2∧NormalizedIdentity.Valid s)

def familyGuardPR:PR 3 :=
  let t:PR 3:=.proj 0
  let s:PR 3:=.proj 1
  let d:PR 3:=.proj 2
  chooseZero t (two frameGuard s d)
    (eqIf t (constant 1)
      (ltIf (one MP.modeP s) (constant 3) (two NormalizedMP.guardPR s d) .zero)
      (eqIf t (constant 2) (one NormalizedIdentity.guardPR s) .zero))

def leafCheckPR:PR 1 :=
  let t:=familyP
  let s:=stateP
  let d:=auxP
  eqIf (leafNode t s d) (.proj 0) (three familyGuardPR t s d) .zero

theorem familyGuardExact (t s d:M):at3 familyGuardPR t s d=O↔FamilyGuard t s d:=by
  unfold familyGuardPR at3 FamilyGuard
  rw [chooseE,Equations.proj]
  change cond t _ _=(O:M)↔_
  by_cases z:t=Z
  · rw [z,condZ,twoE,Equations.proj,Equations.proj]
    change at2 frameGuard s d=O↔_
    rw [frameGuardExact]
    have n1:(Z:M)≠O:=fun e=>Equations.nz _ e.symm
    have n2:(Z:M)≠lit 2:=fun e=>Equations.nz _ e.symm
    simp [n1,n2]
  · rw [condNZ z,eqIfE',constE,Equations.proj]
    change (if t=lit 1 then _ else _)=(O:M)↔_
    by_cases o:t=O
    · rw [show t=lit 1 from o,ite_eq_left rfl]
      have n2:(O:M)≠lit 2:=fun e=>by have r:=litInjective 1 2 e;contradiction
      by_cases l:MP.modeM s<ₚlit 3
      · rw [ltIfYes _ _ _ _ _ (show eval (one MP.modeP (.proj 1)) (push (lit 1:M) (push s (push d Fin.elim0)))<ₚeval (constant 3) (push (lit 1:M) (push s (push d Fin.elim0))) by rw [oneE,Equations.proj,constE];exact l),twoE,Equations.proj,Equations.proj]
        change at2 NormalizedMP.guardPR s d=O↔_
        rw [NormalizedMP.guardExact];simp [show (lit 1:M)=O from rfl,show (O:M)≠Z from Equations.nz _,n2,l]
      · rw [ltIfNo _ _ _ _ _ (show eval (constant 3) (push (lit 1:M) (push s (push d Fin.elim0)))≤ₚeval (one MP.modeP (.proj 1)) (push (lit 1:M) (push s (push d Fin.elim0))) by rw [oneE,Equations.proj,constE];exact (leOrLt _ _).resolve_right l),Equations.zero]
        simp [show (lit 1:M)=O from rfl,show (O:M)≠Z from Equations.nz _,n2,l,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    · rw [ite_eq_right (show t≠lit 1 from o),eqIfE',constE,Equations.proj]
      change (if t=lit 2 then _ else _)=(O:M)↔_
      by_cases b:t=lit 2
      · rw [ite_eq_left b,oneE,Equations.proj];change at1 NormalizedIdentity.guardPR s=O↔_
        rw [NormalizedIdentity.guardExact];simp [b,show (lit 2:M)≠Z from Equations.nz _,show (lit 2:M)≠O from fun e=>by have h:=litInjective 2 1 e;contradiction]
      · rw [ite_eq_right b,Equations.zero]
        simp [z,o,b,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem leafCheckExact (p:M):at1 leafCheckPR p=O↔
    p=leafM (familyM p) (stateM p) (budgetM p) ∧ FamilyGuard (familyM p) (stateM p) (budgetM p) := by
  unfold leafCheckPR at1
  rw [eqIfE',nodeRead,Equations.proj]
  change (if leafM (familyM p) (stateM p) (budgetM p)=p then _ else _)=(O:M)↔_
  by_cases e:leafM (familyM p) (stateM p) (budgetM p)=p
  · rw [ite_eq_left e,threeExact];change at3 familyGuardPR (familyM p) (stateM p) (budgetM p)=O↔_
    rw [familyGuardExact];exact ⟨fun h=>⟨e.symm,h⟩,fun h=>h.2⟩
  · rw [ite_eq_right e,Equations.zero]
    exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun a=>False.elim (e a.1.symm)⟩

#print axioms leafCheckExact
end PALogic.Spec.PA.Signed.Preproof.SourceLeaf
