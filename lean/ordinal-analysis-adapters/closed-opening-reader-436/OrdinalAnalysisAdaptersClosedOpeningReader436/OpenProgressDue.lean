import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressBackwardPrenex
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemGuards
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemRead

/-! Eventual execution of the actual finite ready test. The bound is
chosen from the semantic addresses, not from an unproved assumption
that the truncated program follows the infinite assignment. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open PRSource Aperture.Bridge Aperture.Code Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressDue : Ops M := modelOps parity s
local instance instModelOpenProgressDue : Model M := modelPRA parity s
local notation "E" => Aperture.PRA.eval

/-- Direct numerical evaluation of the finite list of oracle addresses
in the already interpreted matrix environment. -/
def oracleAddresses (i : Nat) (matrix : Formula) (w : M) : List M :=
  (oracleTerms i matrix).map (fun t=>pairN Z (s.termValue ES HE t (decodedEnv parity s w)))

theorem bitAddrEval {k : Nat} (p : PR k) (xs : Fin k→M) :
    E (bitAddr p) xs=pairN Z (E p xs) := by
  rw [bitAddr,pairE,Equations.zero]

theorem lenEval {k : Nat} (p : PR k) (xs : Fin k→M) :
    E (len p) xs=width (E p xs) := by rw [len,oneE,lengthM]

theorem planEnvRead (p : Prenex.Form) (F : M→M) (U : Nat→M) (g u z : M)
    (slotRead : ∀ j,j<ₚ width g→slot j g=F j)
    (uRead : ∀ j,j<universalCount p.quantifiers→slot (lit j) u=U j)
    (addressDue : ∀ a∈(semRun parity s F U p.quantifiers (semInit parity s z)).addresses,a<ₚ width g) :
    readPlan parity s (assignment p.quantifiers) g u z=
      semRun parity s F U p.quantifiers (semInit parity s z) := by
  have he := semRunBoundedAgreement parity s F (fun j=>slot (lit j) u) U p.quantifiers
    (semInit parity s z) (fun j _ hj=>uRead j (by simpa [semInit] using hj))
  have hr := readRun parity s F g u z p.quantifiers initialPlan slotRead (Or.inr (by rw [readInit parity s,he];exact addressDue))
  rw [readInit parity s,he] at hr
  exact hr

theorem actualReady (i : Nat) (p : Prenex.Form) (F : M→M) (U : Nat→M) (g u z : M)
    (slotRead : ∀ j,j<ₚ width g→slot j g=F j)
    (uRead : ∀ j,j<universalCount p.quantifiers→slot (lit j) u=U j)
    (uWidth : width u=lit (universalCount p.quantifiers)) (uDue : u<ₚ width g)
    (addressDue : ∀ a∈(semRun parity s F U p.quantifiers (semInit parity s z)).addresses,a<ₚ width g)
    (oracleDue : ∀ a∈oracleAddresses parity s i p.matrix
      (semRun parity s F U p.quantifiers (semInit parity s z)).env,a<ₚ width g) :
    E (readyPR i p) (vec3 parity s g u z)=Aperture.PRA.O := by
  let st := semRun parity s F U p.quantifiers (semInit parity s z)
  have h := planEnvRead parity s p F U g u z slotRead uRead addressDue
  have henv : E (assignment p.quantifiers).env (vec3 parity s g u z)=st.env :=
    congrArg SemState.env h
  have hadd : (assignment p.quantifiers).addresses.map (fun a=>E a (vec3 parity s g u z))=st.addresses :=
    congrArg SemState.addresses h
  apply (readyRead i p _).2
  simp only [lenEval,Equations.proj]
  refine ⟨uDue,?_,?_,?_⟩
  · have he : (assignment p.quantifiers).universals=universalCount p.quantifiers := by
      simpa [assignment,initialPlan] using planUniversals p.quantifiers initialPlan
    change width u=lit (assignment p.quantifiers).universals
    rw [he,uWidth]
  · intro a ha
    apply addressDue
    rw [←hadd]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  · intro t ht
    simp only [bitAddrEval,oneE,envTermValue parity s,henv]
    apply oracleDue
    exact List.mem_map.mpr ⟨t,ht,rfl⟩

/-- The actual checked matrix at a word with enough cells reads the
same semantic assignment environment as the strategy. -/
theorem dueMatrix (i : Nat) (p : Prenex.Form) (F : M→M) (U : Nat→M) (g u z : M)
    (valid : modelValid parity s i p g z)
    (slotRead : ∀ j,j<ₚ width g→slot j g=F j)
    (uRead : ∀ j,j<universalCount p.quantifiers→slot (lit j) u=U j)
    (uWidth : width u=lit (universalCount p.quantifiers)) (uDue : u<ₚ width g)
    (addressDue : ∀ a∈(semRun parity s F U p.quantifiers (semInit parity s z)).addresses,a<ₚ width g)
    (oracleDue : ∀ a∈oracleAddresses parity s i p.matrix
      (semRun parity s F U p.quantifiers (semInit parity s z)).env,a<ₚ width g) :
    s.evalWith ES HE i (bitsAt parity s g) p.matrix
      (decodedEnv parity s (semRun parity s F U p.quantifiers (semInit parity s z)).env) := by
  have hr := actualReady parity s i p F U g u z slotRead uRead uWidth uDue addressDue oracleDue
  have henv : modelEval parity s (assignment p.quantifiers).env (vec3 parity s g u z)=
      (semRun parity s F U p.quantifiers (semInit parity s z)).env :=
    congrArg SemState.env (planEnvRead parity s p F U g u z slotRead uRead addressDue)
  have h := valid.2 u ((modelOne parity s).symm.trans hr.symm)
  rwa [henv] at h

#print axioms planEnvRead
#print axioms actualReady
#print axioms dueMatrix
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
