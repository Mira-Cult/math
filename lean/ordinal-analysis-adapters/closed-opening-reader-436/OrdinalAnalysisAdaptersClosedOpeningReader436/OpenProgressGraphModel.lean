import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressGraphTotal
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressModelAtoms
import PRALogic.Model
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge UniformHenkin
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
abbrev ModelNumber := s.Carrier eqGraphSymbol (eqGraphParity (R:=R) parity)
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol

def modelGraph {n : Nat} (p : PR n) (xs : Fin n→M) (y : M) : Prop :=
  s.arithRel ES HE (graphSymbol p) (y::List.ofFn xs)

def vars (n : Nat) : List NTerm := List.ofFn (fun i : Fin n=>.var i.val)

def envWith {n : Nat} (xs : Fin n→M) (y z : M) (i : Nat) : M :=
  if h:i<n then xs ⟨i,h⟩ else if i=n then y else z

theorem envWithArg {n : Nat} (xs : Fin n→M) (y z : M) (i : Fin n) :
    envWith parity s xs y z i.val=xs i := by simp [envWith,i.isLt]
theorem envWithY {n : Nat} (xs : Fin n→M) (y z : M) :
    envWith parity s xs y z n=y := by simp [envWith]
theorem envWithZ {n : Nat} (xs : Fin n→M) (y z : M) :
    envWith parity s xs y z (n+1)=z := by simp [envWith,show ¬n+1<n by omega]

theorem varsValue {n : Nat} (xs : Fin n→M) (y z : M) :
    (vars n).map (fun t=>s.termValue ES HE t (envWith parity s xs y z))=List.ofFn xs := by
  unfold vars
  rw [List.map_ofFn]
  congr 1
  funext i
  change s.termValue ES HE (.var i.val) (envWith parity s xs y z)=xs i
  rw [s.termValueVar,envWithArg]

theorem modelGraphTotal {n : Nat} (p : PR n) (xs : Fin n→M) : ∃ y,modelGraph parity s p xs y := by
  let ρ := envWith parity s xs (s.zero ES HE) (s.zero ES HE)
  have d := uniformGraphTotal (R:=R) (B:=B) parity p (vars n) (by simp [vars])
  have h := s.evalProof ES HE _ (UniformInitial.ofParametric s.valuation d) ρ
  unfold total at h
  rw [s.evalEx] at h
  obtain ⟨y,hy⟩:=h
  unfold graphBody graphAtom at hy
  rw [s.evalArith] at hy
  simp only [List.map_cons,s.termValueVar,Seed.bindEnv,List.map_map] at hy
  have e : (vars n).map (fun t=>s.termValue ES HE (t.rename Nat.succ) (Seed.bindEnv y ρ))=List.ofFn xs := by
    unfold vars
    rw [List.map_ofFn]
    congr 1
    funext i
    change s.termValue ES HE (.var (i.val+1)) (Seed.bindEnv y ρ)=xs i
    rw [s.termValueVar]
    exact envWithArg parity s xs _ _ i
  refine ⟨y,?_⟩
  unfold modelGraph
  rw [←e]
  simpa [Function.comp_def] using hy

include parity in
theorem stableEq (x y : Nat) : stableTruth base ES [x,y]=true ↔ x=y := by
  unfold stableTruth eqGraphSymbol
  rw [eraseExternalGraph]
  exact parity (.proj (0:Fin 1)) x [y] rfl

theorem modelGraphFunctional {n : Nat} (p : PR n) (xs : Fin n→M) (y z : M)
    (hy : modelGraph parity s p xs y) (hz : modelGraph parity s p xs z) : y=z := by
  let ρ := envWith parity s xs y z
  have d := graphFunctional (B:=emptyBank) (stableGraphParity parity) ES
    (stableEq parity) p (vars n) (by simp [vars]) (.var n) (.var (n+1))
  have q := d.relabelParametric (B:=B) (truth:=thresholdTruth R base 1) eraseExternal
    (thresholdRelabel (R:=R) (base:=base))
  have q' : ParametricProof B (thresholdTruth R base 1)
      [.arith ES [.var n,.var (n+1)] true,(graphAtom p (vars n) (.var n)).neg,
        (graphAtom p (vars n) (.var (n+1))).neg] := by
    simpa only [List.map_cons,List.map_nil,Formula.mapSymbolsNeg,relabelGraphAtom,
      Formula.mapSymbols,eqGraphSymbol,eraseExternalGraph] using q
  obtain ⟨a,ha,h⟩:=s.evalSequent ES HE _ (UniformInitial.ofParametric s.valuation q') ρ
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at ha
  rcases ha with e|e|e
  · subst a
    rw [s.evalArith] at h
    simp only [List.map_cons,List.map_nil,s.termValueVar,ρ,envWithY,envWithZ,s.arithEq] at h
    exact h
  · subst a
    rw [s.evalNeg] at h
    apply False.elim
    apply h
    unfold graphAtom
    rw [s.evalArith]
    simp only [List.map_cons,s.termValueVar,ρ,envWithY,varsValue]
    exact hy
  · subst a
    rw [s.evalNeg] at h
    apply False.elim
    apply h
    unfold graphAtom
    rw [s.evalArith]
    simp only [List.map_cons,s.termValueVar,ρ,envWithZ,varsValue]
    exact hz

def modelEval {n : Nat} (p : PR n) (xs : Fin n→M) : M :=
  Classical.choose (modelGraphTotal parity s p xs)

theorem modelEvalGraph {n : Nat} (p : PR n) (xs : Fin n→M) (y : M) :
    modelGraph parity s p xs y ↔ y=modelEval parity s p xs := by
  constructor
  · intro h
    exact modelGraphFunctional parity s p xs y _ h (Classical.choose_spec (modelGraphTotal parity s p xs))
  · rintro rfl;exact Classical.choose_spec (modelGraphTotal parity s p xs)

@[instance_reducible] def modelOps : Aperture.PRA.Ops M := ⟨modelEval parity s⟩

#print axioms modelGraphTotal
#print axioms modelGraphFunctional
#print axioms modelEvalGraph
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
