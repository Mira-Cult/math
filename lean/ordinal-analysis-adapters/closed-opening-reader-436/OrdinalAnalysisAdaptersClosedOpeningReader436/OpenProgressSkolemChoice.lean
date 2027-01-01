import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressPackedEnv
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressLeastPath
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSkolemChoice : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemChoice : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "T" => ModelExpr parity s

/-- Every fixed finite prenex suffix with a definable unary oracle is
itself first-order definable on the actual packed assignment. -/
def suffixDef (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0))) (A : Formula) :
    D (fun xs : Fin 1→M=>s.evalWith ES HE i Y A (decodedEnv parity s (xs 0))) := by
  refine ⟨ND.envEvalOracle A i dY.formula.shiftParams (.var 0),dY.params,?_⟩
  intro xs
  have hρ : s.envPrefix ES HE xs dY.params=Seed.bindEnv (xs 0) dY.params := by
    funext j
    cases j with
    | zero=>rfl
    | succ j=>
      have e := s.envPrefixParam ES HE xs dY.params j
      rw [Nat.add_comm 1 j] at e
      exact e
  rw [hρ,←s.evalWithOriginal ES HE i,envEvalOracleRead parity s,s.termValueVar]
  apply s.evalWithCongr
  intro x
  rw [s.evalWithOriginal,s.evalShiftParams]
  have hρx : Seed.bindEnv x dY.params=s.envPrefix ES HE (fun _ : Fin 1=>x) dY.params := by
    funext j
    cases j with
    | zero=>rfl
    | succ j=>
      have e := s.envPrefixParam ES HE (fun _ : Fin 1=>x) dY.params j
      rw [Nat.add_comm 1 j] at e
      exact e.symm
  rw [hρx]
  exact dY.exact _

/-- The least satisfying witness of a fixed suffix, with zero as the
canonical default when no witness exists. Both branches are literal
first-order formulas in the source model. -/
def selectSpec (C : M→M→Prop) (y x : M) : Prop :=
  leastChild parity s C y x ∨ ((∀ z,¬C z x) ∧ y=Z)

def selectDef (C : M→M→Prop) (dC : D (fun xs : Fin 2→M=>C (xs 0) (xs 1))) :
    D (fun xs : Fin 2→M=>selectSpec parity s C (xs 0) (xs 1)) := by
  let z : T 3 := ModelExpr.arg 0
  let x : T 3 := ModelExpr.arg 2
  let y : T 2 := ModelExpr.arg 0
  let dnone := (z.binary x dC).neg.all
  exact (leastChildDef parity s C dC).disj ((dnone.congr (fun _=>Iff.rfl)).conj
    (y.eq (ModelExpr.param Z)))

theorem selectTotal (C : M→M→Prop) (dC : D (fun xs : Fin 2→M=>C (xs 0) (xs 1))) (x : M) :
    ∃ y,selectSpec parity s C y x := by
  by_cases h : ∃ y,C y x
  · obtain ⟨y,hy⟩ := leastChildTotal parity s C dC x h
    exact ⟨y,Or.inl hy⟩
  · exact ⟨Z,Or.inr ⟨fun z hz=>h ⟨z,hz⟩,rfl⟩⟩

theorem selectUnique (C : M→M→Prop) {x y z : M}
    (hy : selectSpec parity s C y x) (hz : selectSpec parity s C z x) : y=z := by
  rcases hy with hy|⟨hy,he⟩ <;> rcases hz with hz|⟨hz,hf⟩
  · exact leastChildUnique parity s hy hz
  · exact False.elim (hz _ hy.1)
  · exact False.elim (hy _ hz.1)
  · exact he.trans hf.symm

def selectExpr (C : M→M→Prop) (dC : D (fun xs : Fin 2→M=>C (xs 0) (xs 1))) : T 1 where
  value xs := Classical.choose (selectTotal parity s C dC (xs 0))
  graph := (selectDef parity s C dC).congr (fun xs=>by
    have h := Classical.choose_spec (selectTotal parity s C dC (xs 1))
    exact ⟨fun g=>selectUnique parity s C g h,fun he=>he.symm ▸ h⟩)

theorem selectExprCorrect (C : M→M→Prop) (dC : D (fun xs : Fin 2→M=>C (xs 0) (xs 1)))
    (x : M) (h : ∃ y,C y x) :
    C ((selectExpr parity s C dC).value (fun _=>x)) x := by
  have hs := Classical.choose_spec (selectTotal parity s C dC x)
  rcases hs with hgood|hbad
  · exact hgood.1
  · obtain ⟨y,hy⟩:=h
    exact False.elim (hbad.1 y hy)

def candidateDef (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) : D (fun xs : Fin 2→M=>
      s.evalWith ES HE i Y A (Seed.bindEnv (xs 0) (decodedEnv parity s (xs 1)))) := by
  let y : T 2 := ModelExpr.arg 0
  let e : T 2 := ModelExpr.arg 1
  let c := ModelExpr.two Candidates.envConsPR y e
  apply (c.unary (suffixDef parity s i Y dY A)).congr
  intro xs
  change s.evalWith ES HE i Y A
    (decodedEnv parity s (at2 Candidates.envConsPR (xs 0) (xs 1))) ↔ _
  rw [decodedCons]

def chooseWitness (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) : T 1 :=
  selectExpr parity s (fun y e=>s.evalWith ES HE i Y A (Seed.bindEnv y (decodedEnv parity s e))) (candidateDef parity s i Y dY A)

theorem chooseWitnessCorrect (i : Nat) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (A : Formula) (e : M) (h : s.evalWith ES HE i Y (.ex A) (decodedEnv parity s e)) :
    s.evalWith ES HE i Y A
      (Seed.bindEnv ((chooseWitness parity s i Y dY A).value (fun _=>e)) (decodedEnv parity s e)) :=
  selectExprCorrect parity s (fun y e=>s.evalWith ES HE i Y A (Seed.bindEnv y (decodedEnv parity s e))) (candidateDef parity s i Y dY A) e h

#print axioms suffixDef
#print axioms chooseWitnessCorrect
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
