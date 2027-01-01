import OrdinalAnalysisAdaptersPAClockReflection436.GroundedSourceRank
import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedIdentityRank
import OrdinalAnalysisAdaptersPAClockReflection436.SourceCrossBudget

/-! Grounded MP source states: the actual original checking guard,
common rule view, and two coefficient fields. The finite rank is
zero except at the original conjunction/identity handoffs. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.NormalizedMP
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] checkedPR

def sourceCheckPR :PR 1:=two checkedPR (one MP.proofP MP.payloadP) (one MP.formP MP.payloadP)
def sourceTagPR :PR 1:=one first (one second (one MP.proofP MP.payloadP))
def validPR :PR 1 :=
  let t:=MP.modeP
  eqIf t (constant 4) (one Identity.idCheckPR MP.payloadP)
    (eqIf sourceCheckPR (constant 1)
      (eqIf t (constant 3) (constant 1)
        (ltIf t (constant 3) (chooseZero sourceTagPR (constant 1) .zero) .zero)) .zero)

theorem validAt (p:M):at1 validPR p=O↔
    (MP.modeM p=lit 4∧Identity.identityAdmitted (MP.payloadM p))∨
    (MP.modeM p=lit 3∧VProof (MP.proofM (MP.payloadM p)) (MP.formM (MP.payloadM p)))∨
    (MP.modeM p<ₚlit 3∧VProof (MP.proofM (MP.payloadM p)) (MP.formM (MP.payloadM p))∧F (G (MP.proofM (MP.payloadM p)))=Z) := by
  unfold validPR at1
  rw [eqIfE',constE]
  change (if MP.modeM p=lit 4 then _ else _)=O↔_
  by_cases h4:MP.modeM p=lit 4
  · rw [ite_eq_left h4,oneE]
    change Identity.identityAdmitted (MP.payloadM p)↔_
    have n3:(lit 4:M)≠lit 3:=fun e=>by have z:=litInjective 4 3 e;contradiction
    have nlt:¬ (lit 4:M)<ₚlit 3:=fun hl=>notLT (lit 4) (leTrans hl (leStep _))
    rw [h4]
    simp [n3,nlt]
  · rw [ite_eq_right h4,eqIfE',constE]
    unfold sourceCheckPR
    simp only [twoE,oneE]
    change (if VProof (MP.proofM (MP.payloadM p)) (MP.formM (MP.payloadM p)) then _ else _)=O↔_
    by_cases h:VProof (MP.proofM (MP.payloadM p)) (MP.formM (MP.payloadM p))
    · rw [ite_eq_left h,eqIfE',constE]
      change (if MP.modeM p=lit 3 then _ else _)=O↔_
      by_cases h3:MP.modeM p=lit 3
      · rw [ite_eq_left h3,constE];simp [h4,h3,h]
        rfl
      · rw [ite_eq_right h3]
        by_cases lt:MP.modeM p<ₚlit 3
        · rw [ltIfYes _ _ _ _ _ (show eval MP.modeP (push p Fin.elim0)<ₚeval (constant 3) (push p Fin.elim0) by rw [constE];exact lt)]
          rw [chooseE]
          unfold sourceTagPR
          simp only [oneE,fE,gE,Equations.zero,constE]
          change cond (F (G (MP.proofM (MP.payloadM p)))) O Z=O↔_
          by_cases z:F (G (MP.proofM (MP.payloadM p)))=Z <;>
            simp [h4,h3,h,lt,z,condZ,condNZ,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
        · rw [ltIfNo _ _ _ _ _ (show eval (constant 3) (push p Fin.elim0)≤ₚeval MP.modeP (push p Fin.elim0) by rw [constE];exact (leOrLt _ _).resolve_right lt),Equations.zero]
          simp [h4,h3,h,lt,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]
    · rw [ite_eq_right h,Equations.zero]
      simp [h4,h,show (Z:M)≠O from fun e=>Equations.nz _ e.symm]

theorem smallMode (t:M)(h:t<ₚlit 3):t=Z∨t=O∨t=lit 2 := by
  rcases casesZS t with z|⟨u,e⟩
  · exact .inl z
  · rcases casesZS u with z|⟨v,f⟩
    · exact .inr (.inl (by rw [e,z];rfl))
    · rcases casesZS v with z|⟨w,g⟩
      · exact .inr (.inr (by rw [e,f,z];rfl))
      · have l:lit 3≤ₚt:=by rw [e,f,g];exact leSucc (leSucc (leSucc (leZ _)))
        exact False.elim (notLT _ (leTrans (leSucc l) h))

theorem validExact (p:M):at1 validPR p=O↔MP.Valid p := by
  rw [validAt]
  constructor
  · rintro (⟨t,h⟩|⟨t,h⟩|⟨t,h,tag⟩)
    · have e:pairN (lit 4) (MP.payloadM p)=p:=by rw [←t];exact decodePair _
      rw [←e];exact MP.Valid.identity _ h
    · have e:pairN (lit 3) (MP.payloadM p)=p:=by rw [←t];exact decodePair _
      rw [←e];exact MP.Valid.source _ h
    · rcases smallMode _ t with z|o|two
      · have e:pairN Z (MP.payloadM p)=p:=by rw [←z];exact decodePair _
        rw [←e];exact MP.Valid.stage0 _ h tag
      · have e:pairN O (MP.payloadM p)=p:=by rw [←o];exact decodePair _
        rw [←e];exact MP.Valid.stage1 _ h tag
      · have e:pairN (lit 2) (MP.payloadM p)=p:=by rw [←two];exact decodePair _
        rw [←e];exact MP.Valid.stage2 _ h tag
  · intro h
    cases h with
    | stage0 s h tag=>
      right;right
      change F (pairN Z s)<ₚlit 3 ∧ VProof (MP.proofM (G (pairN Z s))) (MP.formM (G (pairN Z s))) ∧ F (G (MP.proofM (G (pairN Z s))))=Z
      rw [fstPair,sndPair]; exact ⟨leSucc (leZ _),h,tag⟩
    | stage1 s h tag=>
      right;right
      change F (pairN O s)<ₚlit 3 ∧ VProof (MP.proofM (G (pairN O s))) (MP.formM (G (pairN O s))) ∧ F (G (MP.proofM (G (pairN O s))))=Z
      rw [fstPair,sndPair]; exact ⟨leSucc (leStep _),h,tag⟩
    | stage2 s h tag=>
      right;right
      change F (pairN (lit 2) s)<ₚlit 3 ∧ VProof (MP.proofM (G (pairN (lit 2) s))) (MP.formM (G (pairN (lit 2) s))) ∧ F (G (MP.proofM (G (pairN (lit 2) s))))=Z
      rw [fstPair,sndPair]; exact ⟨leR _,h,tag⟩
    | source s h=>
      right;left
      change F (pairN (lit 3) s)=lit 3 ∧ VProof (MP.proofM (G (pairN (lit 3) s))) (MP.formM (G (pairN (lit 3) s)))
      rw [fstPair,sndPair];exact ⟨rfl,h⟩
    | identity p h=>
      left
      change F (pairN (lit 4) p)=lit 4 ∧ Identity.identityAdmitted (G (pairN (lit 4) p))
      rw [fstPair,sndPair];exact ⟨rfl,h⟩

def coeffPR :PR 1 :=
  let t:=MP.modeP
  let h:=one MP.twiceHeightPR MP.payloadP
  eqIf t (constant 1) h
    (eqIf t (constant 2) .zero (eqIf t (constant 4) .zero (inc h)))

def countPR :PR 1 :=
  eqIf MP.modeP (constant 2) (one MP.conjCountPR MP.payloadP)
    (eqIf MP.modeP (constant 4) (one Identity.countPR MP.payloadP) .zero)

def coeff (p:M):M:=at1 coeffPR p
def count (p:M):M:=at1 countPR p

theorem coeffExact (p:M):coeff p=
    if MP.modeM p=O then MP.twice (F (MP.proofM (MP.payloadM p))) else
    if MP.modeM p=lit 2 then Z else if MP.modeM p=lit 4 then Z else S (MP.twice (F (MP.proofM (MP.payloadM p)))) := by
  unfold coeff coeffPR at1
  simp only [eqIfE',oneE,constE,Equations.zero,incE]
  have e:at1 MP.twiceHeightPR (MP.payloadM p)=MP.twice (F (MP.proofM (MP.payloadM p))):=by
    unfold MP.twiceHeightPR MP.twice at1
    simp only [addE,oneE,fE];rfl
  change (if MP.modeM p=O then at1 MP.twiceHeightPR (MP.payloadM p) else if MP.modeM p=lit 2 then Z else if MP.modeM p=lit 4 then Z else S (at1 MP.twiceHeightPR (MP.payloadM p)))=_
  rw [e]

theorem countExact (p:M):count p=
    if MP.modeM p=lit 2 then MP.conjCount (MP.payloadM p) else
    if MP.modeM p=lit 4 then Identity.countM (MP.payloadM p) else Z := by
  unfold count countPR at1
  simp only [eqIfE',oneE,constE,Equations.zero]
  rw [MP.conjCountExact];rfl

def rankPR :PR 1:=two scaledRankPR coeffPR countPR
def rankM (p:M):M:=at1 rankPR p
theorem rankExact (p:M):rankM p=scaledRank (coeff p) (count p) := by
  unfold rankM rankPR at1;rw [twoE];rfl

#print axioms validExact
#print axioms rankExact
end PALogic.Spec.PA.Signed.NormalizedMP
