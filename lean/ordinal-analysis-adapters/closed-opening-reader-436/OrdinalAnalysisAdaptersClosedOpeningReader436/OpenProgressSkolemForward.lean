import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemForwardBase
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.Code Aperture.PRA UniformHenkin PRSource
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
noncomputable section
open Classical
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSkolemForward : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemForward : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "E" => Aperture.PRA.eval
local notation "O1" => @Aperture.PRA.O M (modelOps parity s)
open ND (pathLookupPR)
local notation "mAt2" => @Aperture.PRA.at2 M (modelOps parity s)

theorem prefixValid (i : Nat) (p : Prenex.Form) (Y : M→Prop)
    (dY : D (fun xs : Fin 1→M=>Y (xs 0))) (z g : M)
    (qf : Prenex.QF p.matrix)
    (start : s.evalWith ES HE i Y p.formula (decodedEnv parity s (consN z Z)))
    (hslot : ∀ j,j<ₚ width g→slot j g=fullAssignment parity s i p Y dY z j) :
    modelValid parity s i p g z := by
  let a := fullStrategy parity s i p Y dY z
  let F := fullAssignment parity s i p Y dY z
  unfold modelValid
  rw [modelOneEq,modelZeroEq]
  constructor
  · intro j hj
    exact prefixBit parity s Y dY a.witnesses g j hslot hj
  · intro u hu
    have hr := (readyRead i p (planVec parity s g u z)).mp hu.symm
    have hcover : ∀ j∈(readPlan parity s (assignment p.quantifiers) g u z).addresses,j<ₚ width g := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      have h := hr.2.2.1 k hk
      rw [forwardLenEval,Equations.proj] at h
      exact h
    have hread := readRun parity s F g u z p.quantifiers initialPlan hslot (Or.inl hcover)
    rw [readInit] at hread
    have henv := congrArg SemState.env hread
    change E (assignment p.quantifiers).env (planVec parity s g u z)=_ at henv
    rw [fullStrategyExec parity s i p Y dY z u] at henv
    change s.evalWith ES HE i (bitsAt parity s g) p.matrix
      (decodedEnv parity s (E (assignment p.quantifiers).env (planVec parity s g u z)))
    have ha : ∀ t∈oracleTerms i p.matrix,
        Y (s.termValue ES HE t (decodedEnv parity s (E (assignment p.quantifiers).env (planVec parity s g u z)))) ↔
        bitsAt parity s g (s.termValue ES HE t (decodedEnv parity s (E (assignment p.quantifiers).env (planVec parity s g u z)))) := by
      intro t ht
      have hidx := hr.2.2.2 t ht
      rw [bitAddressEval,oneE,envTermValue parity s,forwardLenEval,Equations.proj] at hidx
      let v : M := s.termValue ES HE t (decodedEnv parity s (E (assignment p.quantifiers).env (planVec parity s g u z)))
      have hbit : fullAssignment parity s i p Y dY z (pairN Z v)=if Y v then O1 else Z := bitAssigned parity s Y dY a.witnesses v
      change Y v ↔ oneM parity s=E bitLookupPR (vec2 parity s g v)
      rw [modelOneEq,bitLookupPR,lookupEval,bitAddressEval,Equations.proj]
      rw [Equations.proj]
      have ev0 : vec2 parity s g v 0=g := rfl
      have ev1 : vec2 parity s g v 1=v := rfl
      rw [ev0,ev1]
      have hidx' : pairN Z v<ₚwidth g := hidx
      rw [hslot _ hidx',hbit]
      by_cases hy:Y v
      · rw [ite_eq_left hy]
        exact iff_of_true hy rfl
      · rw [ite_eq_right hy]
        exact iff_of_false hy (@oneZero M (modelOps parity s) (modelPRA parity s))
    apply (matrixOracleAgree parity s i p.matrix qf Y (bitsAt parity s g) _ ha).mp
    rw [henv]
    exact fullStrategyTruth parity s i p Y dY z u start

#print axioms prefixValid
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
