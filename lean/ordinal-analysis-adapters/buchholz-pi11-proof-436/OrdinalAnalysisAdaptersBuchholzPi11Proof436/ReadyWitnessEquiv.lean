import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveDischarge
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyWitnessHighCore
import ParameterFreeReadersCoding.WitnessOracleCongruence
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
variable {B : Bank} {truth : Nat→List Nat→Bool}
derive_ready impliesTrans
derive_ready impliesContra
derive_ready instImpRefl
derive_ready mapConjRight
derive_ready mapConjLeft
derive_ready mapDisjRight
derive_ready mapDisjLeft
attribute [local simp] liftRenameAt instArrow instGood inst_param
@[local simp] theorem negLiftRenameAtReady (A : Formula) : ((A.rename (renLift Nat.succ)).neg).at (.var 0)=A.neg := by rw [←Formula.neg_rename,liftRenameAt]
derive_ready mapAll
derive_ready mapEx
derive_ready goodContra
derive_ready callCompMono
derive_ready arrowVariance

def InstEquiv.ready {A C : Formula} (d : InstEquiv B truth A C) (h : PR 2) (p : PR 3) : Prop :=
  (∀ v ρ,PRAReady h p (d.1 v ρ)) ∧ (∀ v ρ,PRAReady h p (d.2 v ρ))
def FormulaEquiv.ready {A C : Formula} (d : FormulaEquiv B truth A C) (h : PR 2) (p : PR 3) : Prop :=
  PRAReady h p d.1 ∧ PRAReady h p d.2
def WitnessEquiv.ready {W V : WitnessData} (d : WitnessEquiv B truth W V) (h : PR 2) (p : PR 3) : Prop :=
  match d with
  | .dummy=>True
  | .arr a b c | .poly a b c=>a.ready h p ∧ b.ready h p ∧ c.ready h p

theorem instEquivRefl_ready (A : Formula) (h : PR 2) (p : PR 3) :
    (instEquivRefl (B:=B) (truth:=truth) A).ready h p := by
  constructor <;> intro v ρ <;> apply instImpRefl_ready
theorem instEquivTrans_ready {A C E : Formula} (a : InstEquiv B truth A C) (b : InstEquiv B truth C E)
    (h : PR 2) (p : PR 3) (ha : a.ready h p) (hb : b.ready h p) : (instEquivTrans a b).ready h p := by
  constructor
  · intro v ρ; apply impliesTrans_ready <;> first | exact ha.1 _ _ | exact hb.1 _ _
  · intro v ρ; apply impliesTrans_ready <;> first | exact ha.2 _ _ | exact hb.2 _ _
theorem instEquivParam_ready {A C : Formula} (d : InstEquiv B truth A C) (σ : Nat→NTerm)
    (h : PR 2) (p : PR 3) (hd : d.ready h p) : (instEquivParam d σ).ready h p := by
  constructor <;> intro v ρ <;> unfold instEquivParam <;> try simp only [id] <;>
    repeat' first | strip_ready_cast | rfl | apply hd.1 | apply hd.2 | simp [inst_param]

theorem formulaEquivRefl_ready (A : Formula) (h : PR 2) (p : PR 3) :
    (formulaEquivRefl (B:=B) (truth:=truth) A).ready h p := by
  constructor <;> apply ND.hyp_ready <;> simp
theorem formulaEquivNeg_ready {A C : Formula} (d : FormulaEquiv B truth A C) (h : PR 2) (p : PR 3) (hd : d.ready h p) :
    (formulaEquivNeg d).ready h p := by
  constructor <;> apply impliesContra_ready <;> first | exact hd.1 | exact hd.2
theorem formulaEquivConj_ready {A C D E : Formula} (a : FormulaEquiv B truth A C) (b : FormulaEquiv B truth D E)
    (h : PR 2) (p : PR 3) (ha : a.ready h p) (hb : b.ready h p) :
    (formulaEquivConj a b).ready h p := by
  constructor <;> apply impliesTrans_ready <;> first | (apply mapConjLeft_ready; first | exact ha.1 | exact ha.2) | (apply mapConjRight_ready; first | exact hb.1 | exact hb.2)
theorem formulaEquivDisj_ready {A C D E : Formula} (a : FormulaEquiv B truth A C) (b : FormulaEquiv B truth D E)
    (h : PR 2) (p : PR 3) (ha : a.ready h p) (hb : b.ready h p) :
    (formulaEquivDisj a b).ready h p := by
  constructor <;> apply impliesTrans_ready <;> first | (apply mapDisjLeft_ready; first | exact ha.1 | exact ha.2) | (apply mapDisjRight_ready; first | exact hb.1 | exact hb.2)
theorem formulaEquivAll_ready {A C : Formula} (d : FormulaEquiv B truth A C) (h : PR 2) (p : PR 3) (hd : d.ready h p) :
    (formulaEquivAll d).ready h p := by
  constructor <;> apply mapAll_ready <;> first | exact hd.1 | exact hd.2
theorem formulaEquivEx_ready {A C : Formula} (d : FormulaEquiv B truth A C) (h : PR 2) (p : PR 3) (hd : d.ready h p) :
    (formulaEquivEx d).ready h p := by
  constructor <;> apply mapEx_ready <;> first | exact hd.1 | exact hd.2
theorem readEquiv_ready {A C : Formula} (d : InstEquiv B truth A C) (v : NTerm) (h : PR 2) (p : PR 3) (hd : d.ready h p) :
    (readEquiv d v).ready h p := ⟨hd.1 _ _,hd.2 _ _⟩
#print axioms formulaEquivEx_ready
end ParameterFreeReaders.Buchholz.ID.Candidates
