import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemMatch
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemRead
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemGuards
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemMatrix
set_option autoImplicit false
set_option maxHeartbeats 100000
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
local instance instOpsOpenProgressSkolemForwardBase : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemForwardBase : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "E" => Aperture.PRA.eval
local notation "O1" => @Aperture.PRA.O M (modelOps parity s)
open ND (pathLookupPR)
local notation "mAt2" => @Aperture.PRA.at2 M (modelOps parity s)

theorem forwardLenEval {k : Nat} (g : PR k) (xs : Fin k→M) :
    E (len g) xs=width (E g xs) := by
  rw [len,oneE]
  exact lengthM _

theorem bitAddressEval {k : Nat} (a : PR k) (xs : Fin k→M) :
    E (bitAddr a) xs=pairN Z (E a xs) := by
  rw [bitAddr,pairE,Equations.zero]

theorem modelOneEq : oneM parity s=(O1 : M) := (modelOne parity s).symm
theorem modelZeroEq : zeroM parity s=(Z : M) := (modelZero parity s Fin.elim0).symm

def fullStrategy (i : Nat) (p : Prenex.Form) (Y : M→Prop)
    (dY : D (fun xs : Fin 1→M=>Y (xs 0))) (z : M) :=
  runStrategy parity s i Y dY p.matrix p.quantifiers (initialStrategy parity s z)

def fullAssignment (i : Nat) (p : Prenex.Form) (Y : M→Prop)
    (dY : D (fun xs : Fin 1→M=>Y (xs 0))) (z : M) :=
  assigned parity s Y dY (fullStrategy parity s i p Y dY z).witnesses

def initialEnv (z : M) : Nat→M := Seed.bindEnv z (fun _=>s.zero ES HE)

/-- If a finite suffix is unary before entering the prenex prefix, the
initial packed environment is exactly the same numerical assignment. -/
theorem initialFormula (i : Nat) (p : Prenex.Form) (Y : M→Prop) (z : M)
    (hscope : ∀ j∈p.formula.free,j=0)
    (h : s.evalWith ES HE i Y p.formula (initialEnv parity s z)) :
    s.evalWith ES HE i Y p.formula (decodedEnv parity s (consN z Z)) := by
  apply (evalWithFreeAgree parity s i Y p.formula _ _ (fun j hj=>?_)).mp h
  rw [hscope j hj]
  exact (slotZ z Z).symm

theorem fullStrategyTruth (i : Nat) (p : Prenex.Form) (Y : M→Prop)
    (dY : D (fun xs : Fin 1→M=>Y (xs 0))) (z u : M)
    (start : s.evalWith ES HE i Y p.formula (decodedEnv parity s (consN z Z))) :
    s.evalWith ES HE i Y p.matrix
      (decodedEnv parity s ((fullStrategy parity s i p Y dY z).env.value (fun _=>u))) :=
  runStrategyRead parity s i Y dY p.matrix p.quantifiers (initialStrategy parity s z) u start

theorem fullStrategyExec (i : Nat) (p : Prenex.Form) (Y : M→Prop)
    (dY : D (fun xs : Fin 1→M=>Y (xs 0))) (z u : M) :
    (semRun parity s (fullAssignment parity s i p Y dY z) (fun j=>slot (lit j) u) p.quantifiers (semInit parity s z)).env=
      (fullStrategy parity s i p Y dY z).env.value (fun _=>u) :=
  (runMatch parity s i Y dY p.matrix p.quantifiers (initialStrategy parity s z) (semInit parity s z) u
    (initialMatch parity s u z)
    (runRoster parity s i Y dY p.matrix p.quantifiers (initialStrategy parity s z) (initialRoster parity s z))
    (runStable parity s i Y dY p.matrix p.quantifiers (initialStrategy parity s z) (initialStable parity s z))).env.symm
theorem prefixBit (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (ws : List (Witness parity s)) (g j : M)
    (hslot : ∀ j,j<ₚ width g→slot j g=assigned parity s Y dY ws j)
    (hj : (O1 : M)=E bitDuePR (vec2 parity s j g)) :
    (Z : M)=mAt2 pathLookupPR g j ∨ O1=mAt2 pathLookupPR g j := by
  have hj' := (bitDueRead (vec2 parity s j g)).mp hj.symm
  have hw : j<ₚ width g := by
    have he := hj'.1
    rw [forwardLenEval,Equations.proj] at he
    exact he
  have ht : Aperture.PRA.Packed.F j=Z := hj'.2
  have he : pairN Z (Aperture.PRA.Packed.G j)=j := by rw [←ht,decodePair]
  have hbit : assigned parity s Y dY ws j=if Y (Aperture.PRA.Packed.G j) then O1 else Z := by
    conv_lhs => rw [←he]
    exact bitAssigned parity s Y dY ws _
  rw [pathLookupM,hslot j hw,hbit]
  by_cases hY : Y (Aperture.PRA.Packed.G j)
  · rw [ite_eq_left hY]
    exact Or.inr rfl
  · rw [ite_eq_right hY]
    exact Or.inl rfl

#print axioms fullStrategyExec
#print axioms prefixBit
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
