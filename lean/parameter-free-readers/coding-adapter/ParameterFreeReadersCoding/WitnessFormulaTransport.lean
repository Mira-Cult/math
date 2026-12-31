import ParameterFreeReaders.BuchholzIDCandidateFormulaTransport
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates

theorem instEnvParam (C : Formula) (σ : Nat→NTerm) (k : Nat) :
    inst C (.var 0) (fun i=>(env k i).subst (liftN k σ))=inst (paramSubst C σ) (.var 0) (env k) := by
  rw [inst_param]
  congr 1
  funext i
  rw [liftN_env]
  exact NTerm.rename_as_subst (σ i) (fun j=>k+j)

theorem arrow_param (s : RuntimeSymbols) (A C : Formula) (σ : Nat→NTerm) :
    paramSubst (arrow s A C) σ=arrow s (paramSubst A σ) (paramSubst C σ) := by
  unfold arrow at ⊢
  simp only [paramSubst,Formula.subst,List.map_cons,List.map_nil,Formula.neg_subst,inst_subst,callOK_subst]
  have hA := instEnvParam A σ 2
  have hC := instEnvParam (good s C) σ 3
  change Formula.conj (.arith s.lambda [.var 0] true)
    (.all (.disj (inst A (.var 0) (fun i=>(env 2 i).subst (liftN 2 σ))).neg
      (.all (.disj (inst (good s C) (.var 0) (fun i=>(env 3 i).subst (liftN 3 σ))).neg
        (callOK s (.var 2) (.var 1) (.var 0)))))) = _
  rw [hA,hC,good_param]
  rfl

/-- Uniform numerical parameter transport of the literal arithmetic
local type candidates, preserving candidate assignment variables. -/
theorem localPred_param (s : RuntimeSymbols) (names ρ : Nat→Formula) (a : NamedTy) (ha : a.localType)
    (σ : Nat→NTerm) : paramSubst (localPred s names ρ a) σ =
      localPred s (fun i=>paramSubst (names i) σ) (fun i=>paramSubst (ρ i) σ) a := by
  induction a with
  | nat | var | named=>rfl
  | arr a b ia ib=>
    simp only [NamedTy.localType] at ha
    simp only [localPred,arrow_param,ia ha.1,ib ha.2]
  | all b=>exact False.elim ha

def shiftPred (C : Formula) : Formula := paramSubst C (fun n=>.var (n+1))

theorem shiftLocal (s : RuntimeSymbols) (names ρ : Nat→Formula) (a : NamedTy) (ha : a.localType) :
    shiftPred (localPred s names ρ a)=localPred s (shiftPred ∘ names) (shiftPred ∘ ρ) a :=
  localPred_param s names ρ a ha _

/-- Locality is invariant under all local substitutions, in particular
the actual type openings permitted by the positive reader grammar. -/
theorem localSubstIff (a : NamedTy) (σ : Nat→NamedTy) (hσ : ∀ i,(σ i).localType) :
    (a.subst σ).localType ↔ a.localType := by
  induction a with
  | nat | named=>rfl
  | var i=>exact ⟨fun _=>True.intro,fun _=>hσ i⟩
  | arr a b ia ib=>simp only [NamedTy.subst,NamedTy.localType,ia,ib]
  | all b=>rfl

#print axioms arrow_param
#print axioms localPred_param
#print axioms localSubstIff
end ParameterFreeReaders.Buchholz.ID.Candidates
