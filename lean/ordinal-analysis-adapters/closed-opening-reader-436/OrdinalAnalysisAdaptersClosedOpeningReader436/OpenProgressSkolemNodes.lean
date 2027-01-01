import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemRead
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.Code Aperture.PRA PRSource UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSkolemNodes : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemNodes : Model M := modelPRA parity s

theorem graph1Read (i : Nat) (X : M→Prop) (p : PR 1) (a t : NTerm) (ρ : Nat→M) :
    s.evalWith ES HE i X (graphAtom p [a] t) ρ ↔
    s.termValue ES HE t ρ=modelEval parity s p (fun _=>s.termValue ES HE a ρ) := by
  apply evalWithGraph
  simp [List.ofFn_succ]

theorem nodeEnvEq (x : M) :
    at1 nodeEnvPR x = consN (at1 (nodeWord (.proj 0)) x)
      (consN (at1 (nodeParameter (.proj 0)) x) Z) := by
  unfold at1 nodeEnvPR push
  simp only [incE,pairE,Equations.zero]
  rfl

theorem nodeValidRead (i : Nat) (p : Prenex.Form) (X : M→Prop) (ρ : Nat→M) :
    s.evalWith ES HE i X (nodeValid i p) ρ ↔
    modelValid parity s i p (at1 (nodeWord (.proj 0)) (ρ 0))
      (at1 (nodeParameter (.proj 0)) (ρ 0)) := by
  unfold nodeValid
  rw [Seed.evalWith]
  have hg (e : M) :
      s.evalWith ES HE i X (graphBody nodeEnvPR [.var 0]) (Seed.bindEnv e ρ) ↔
      e=at1 nodeEnvPR (ρ 0) := by
    change s.evalWith ES HE i X (graphAtom nodeEnvPR [.var 1] (.var 0)) (Seed.bindEnv e ρ) ↔ _
    rw [graph1Read]
    simp only [s.termValueVar,Seed.bindEnv]
    rfl
  have hv (e : M) :
      s.evalWith ES HE i X (ND.envEval (validWord i p) (.var 0)) (Seed.bindEnv e ρ) ↔
      modelValid parity s i p (decodedEnv parity s e 0) (decodedEnv parity s e 1) := by
    rw [envEvalWithRead,s.termValueVar,validWordRead]
    rfl
  change (∃ e, s.evalWith ES HE i X (graphBody nodeEnvPR [.var 0]) (Seed.bindEnv e ρ) ∧
      s.evalWith ES HE i X (ND.envEval (validWord i p) (.var 0)) (Seed.bindEnv e ρ)) ↔ _
  simp only [hg,hv,exists_eq_left]
  rw [nodeEnvEq]
  unfold decodedEnv
  simp only [lit]
  rw [slotZ,slotS,slotZ]

theorem treeChildRead (i k : Nat) (p : Prenex.Form) (X : M→Prop) (ρ : Nat→M) :
    s.evalWith ES HE i X (treeChild i k p) ρ ↔
    oneM parity s=modelEval parity s (childShapePR k) (vec2 parity s (ρ 0) (ρ 1)) ∧
    modelValid parity s i p (at1 (nodeWord (.proj 0)) (ρ 0))
      (at1 (nodeParameter (.proj 0)) (ρ 0)) ∧
    modelValid parity s i p (at1 (nodeWord (.proj 0)) (ρ 1))
      (at1 (nodeParameter (.proj 0)) (ρ 1)) := by
  unfold treeChild
  rw [Seed.evalWith,Seed.evalWith,graph2Read]
  simp only [s.termValueNum,s.termValueVar,oneM]
  rw [evalWithAt,evalWithAt,nodeValidRead,nodeValidRead]
  simp only [s.termValueVar,Seed.bindEnv]

#print axioms nodeValidRead
#print axioms treeChildRead
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
