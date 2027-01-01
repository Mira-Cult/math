import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemExecution
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressPackedEnv

/-! Inverse reading of a universally successful external finite
prenex strategy. Existential cells depend only on the already-seen
universal prefix, while each arbitrary universal value is inserted
at its next position. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open PRSource Aperture.Bridge Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressBackwardPrenex : Ops M := modelOps parity s
local instance instModelOpenProgressBackwardPrenex : Model M := modelPRA parity s

theorem decodeConsN (x w : M) :
    decodedEnv parity s (consN x w)=Seed.bindEnv x (decodedEnv parity s w) := by
  rw [←packedCons parity s,decodedCons parity s]

theorem prenexFromRuns (i : Nat) (Y : M→Prop) (F : M→M) (qs : List Bool) (matrix : Formula)
    (a : SemState parity s)
    (h : ∀ U : Nat→M,s.evalWith ES HE i Y matrix
      (decodedEnv parity s (semRun parity s F U qs a).env)) :
    s.evalWith ES HE i Y (Prenex.quantify qs matrix) (decodedEnv parity s a.env) := by
  induction qs generalizing a with
  | nil => exact h (fun _=>Z)
  | cons q qs ih =>
    cases q with
    | true =>
      change ∀ x,s.evalWith ES HE i Y (Prenex.quantify qs matrix) (Seed.bindEnv x (decodedEnv parity s a.env))
      intro x
      let a' : SemState parity s :=
        ⟨a.position+1,a.universals+1,pathPush parity s a.uPrefix x,consN x a.env,a.addresses⟩
      rw [←decodeConsN parity s]
      apply ih a'
      intro U
      let V : Nat→M := fun j=>if j=a.universals then x else U j
      have hv := h V
      have e : semStep parity s F V true a=a' := by
        simp only [semStep,ite_true,V,a']
      change s.evalWith ES HE i Y matrix (decodedEnv parity s (semRun parity s F V qs
        (semStep parity s F V true a)).env) at hv
      rw [e,semRunAgreement parity s F V U qs a' (fun j hj=>by
        have hn : j≠a.universals := by change a.universals+1≤j at hj;omega
        simp [V,hn])] at hv
      exact hv
    | false =>
      change ∃ x,s.evalWith ES HE i Y (Prenex.quantify qs matrix) (Seed.bindEnv x (decodedEnv parity s a.env))
      let x := F (pairN (lit (a.position+1)) a.uPrefix)
      refine ⟨x,?_⟩
      let a' : SemState parity s :=
        ⟨a.position+1,a.universals,a.uPrefix,consN x a.env,a.addresses++[pairN (lit (a.position+1)) a.uPrefix]⟩
      rw [←decodeConsN parity s]
      apply ih a'
      intro U
      exact h U

def universalCount : List Bool→Nat
  | []=>0
  | true::qs=>universalCount qs+1
  | false::qs=>universalCount qs

theorem planUniversals (qs : List Bool) (a : AssignmentPlan) :
    (qs.foldl (fun a q=>assignmentStep q a) a).universals=a.universals+universalCount qs := by
  induction qs generalizing a with
  | nil=>simp [universalCount]
  | cons q qs ih=>
    rw [List.foldl_cons,ih]
    cases q <;> simp [assignmentStep,universalCount,Nat.add_assoc,Nat.add_comm]

theorem semRunBoundedAgreement (F : M→M) (U V : Nat→M) (qs : List Bool)
    (a : SemState parity s)
    (h : ∀ j,a.universals≤j→j<a.universals+universalCount qs→U j=V j) :
    semRun parity s F U qs a=semRun parity s F V qs a := by
  induction qs generalizing a with
  | nil=>rfl
  | cons q qs ih=>
    cases q with
    | false=>exact ih _ h
    | true=>
      change semRun parity s F U qs ⟨a.position+1,a.universals+1,pathPush parity s a.uPrefix (U a.universals),
        consN (U a.universals) a.env,a.addresses⟩ =
        semRun parity s F V qs ⟨a.position+1,a.universals+1,pathPush parity s a.uPrefix (V a.universals),
          consN (V a.universals) a.env,a.addresses⟩
      rw [h a.universals (Nat.le_refl _) (by simp only [universalCount];omega)]
      apply ih
      intro j h1 h2
      change a.universals+1≤j at h1
      change j<a.universals+1+universalCount qs at h2
      exact h j (by omega) (by simp only [universalCount];omega)

/-- Every externally finite list of internal model numbers has a
strict internal upper bound. No well-foundedness of the model order
outside its first-order induction is being assumed. -/
theorem finiteStrictBound (xs : List M) : ∃ b,∀ x∈xs,x<ₚ b := by
  induction xs with
  | nil=>exact ⟨Z,by simp⟩
  | cons x xs ih=>
    obtain ⟨b,hb⟩:=ih
    rcases leOrLt x b with h|h
    · refine ⟨S b,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with he|hy
      · subst y
        exact leSucc h
      · exact leTrans (hb y hy) (leStep _)
    · refine ⟨S x,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with he|hy
      · subst y
        exact leR _
      · exact leTrans (hb y hy) (leTrans (leStep _) (leTrans h (leStep _)))

#print axioms prenexFromRuns
#print axioms semRunBoundedAgreement
#print axioms finiteStrictBound
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
