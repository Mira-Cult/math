import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeBank
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemNodes
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge PRSource UniformHenkin
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool}
variable (n d m : Nat) (parity : GraphParity base)
variable (s : Seed (nativeBank n d m) (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol

theorem nativeBankAt (i : Nat) (hi : i<m) :
    (nativeBank n d m).operator i=layerOperator n d i := by
  unfold Bank.operator nativeBank
  rw [List.getElem?_map,List.getElem?_range hi]
  rfl

def childFormula (i : Nat) := Skolem.bankChild i (layerTests n d i) 1
def childRel (i : Nat) (y x : M) : Prop :=
  s.Eval ES HE (childFormula n d i) (Seed.bindEnv y (Seed.bindEnv x (fun _=>s.zero ES HE)))
def row (i : Nat) (x : M) : Prop := s.rowRel ES HE i x

def childDef (i : Nat) :
    s.Definable ES HE (fun xs : Fin 2→M=>childRel n d m parity s i (xs 0) (xs 1)) := by
  refine ⟨childFormula n d i,fun _=>s.zero ES HE,?_⟩
  intro xs
  unfold childRel
  have h : s.envPrefix ES HE xs (fun _=>s.zero ES HE)=Seed.bindEnv (xs 0) (Seed.bindEnv (xs 1) (fun _=>s.zero ES HE)) := by
    funext j
    cases j with
    | zero=>rfl
    | succ j =>
      cases j with
      | zero=>rfl
      | succ j =>
        have e := s.envPrefixParam ES HE xs (fun _=>s.zero ES HE) j
        rw [show 2+j=j+1+1 by omega] at e
        exact e
  rw [h]

theorem childEval (i : Nat) (X : M→Prop) (ρ : Nat→M) (y x : M) :
    s.evalWith ES HE i X (childFormula n d i) (Seed.bindEnv y (Seed.bindEnv x ρ)) ↔
      childRel n d m parity s i y x := by
  apply (s.evalWithLower ES HE i X (childFormula n d i) _ (Skolem.bankChildLower i 1 _ (layerTestsLower n d i))).trans
  unfold childRel
  rw [←s.evalWithOriginal ES HE i,←s.evalWithOriginal ES HE i]
  apply evalWithFreeAgree parity s
  intro j hj
  have hb := Skolem.bankChildScope i 1 (layerTests n d i) j hj
  cases j with
  | zero=>rfl
  | succ k=>cases k with
    | zero=>rfl
    | succ k=>omega

theorem operatorRead (i : Nat) (hi : i<m) (X : M→Prop) (ρ : Nat→M) (x : M) :
    s.evalWith ES HE i X ((nativeBank n d m).operator i) (Seed.bindEnv x ρ) ↔
      (∀ y,childRel n d m parity s i y x→X y) := by
  rw [nativeBankAt n d m i hi]
  change s.evalWith ES HE i X (.all (.disj (childFormula n d i).neg (.row i (.var 0) true)))
    (Seed.bindEnv x ρ) ↔ _
  rw [Seed.evalWith]
  apply forall_congr'
  intro y
  rw [Seed.evalWith,evalWithNeg,childEval n d m parity s]
  simp only [Seed.evalWith,s.termValueVar,Seed.bindEnv]
  exact ⟨fun h hc=>h.resolve_left (fun hn=>hn hc),
    fun h=>Classical.em _ |>.elim (fun hc=>Or.inr (h hc)) Or.inl⟩

theorem rowClosed (i : Nat) (hi : i<m) (x : M)
    (h : ∀ y,childRel n d m parity s i y x→ row n d m parity s i y) :
    row n d m parity s i x := by
  let ρ : Nat→M := Seed.bindEnv x (fun _=>s.zero ES HE)
  have ht : s.Eval ES HE (((nativeBank n d m).operator i).at (.var 0)) ρ := by
    rw [s.evalAt,s.termValueVar]
    -- The operator is unary, so the unused environment shifts have no effect.
    rw [←s.evalWithOriginal ES HE i]
    apply (operatorRead n d m parity s i hi (row n d m parity s i) ρ x).2 h
  have hrow := s.evalClosure ES HE i (by rw [nativeBankLength];exact hi) ρ (.var 0) ht
  simpa [ρ,s.termValueVar,Seed.bindEnv,row] using hrow

theorem rowLeast (i : Nat) (hi : i<m) (F : Formula) (ρ : Nat→M)
    (closed : ∀ x,(∀ y,childRel n d m parity s i y x→s.Eval ES HE F (Seed.bindEnv y ρ)) →
      s.Eval ES HE F (Seed.bindEnv x ρ))
    (x : M) (hrow : row n d m parity s i x) :
    s.Eval ES HE F (Seed.bindEnv x ρ) := by
  -- Parameters are supplied by the term model's actual named representatives.
  let σ := Seed.bindEnv x ρ
  -- Move F's parameter slots up once so binding at a variable in σ
  -- preserves exactly the original environment.
  have hclose : ∀ z,s.evalWith ES HE i (fun y=>s.Eval ES HE F.shiftParams (Seed.bindEnv y σ))
      ((nativeBank n d m).operator i) (Seed.bindEnv z σ)→
      s.Eval ES HE F.shiftParams (Seed.bindEnv z σ) := by
    intro z hz
    rw [s.evalShiftParams]
    apply closed
    intro y hy
    have e := (operatorRead n d m parity s i hi _ σ z).1 hz y hy
    exact (s.evalShiftParams ES HE F ρ x y).1 e
  have e := s.evalLeast ES HE i (by rw [nativeBankLength];exact hi) F.shiftParams σ (.var 0) hclose
    (by simpa [σ,row,s.termValueVar,Seed.bindEnv] using hrow)
  rw [s.termValueVar, s.evalShiftParams] at e
  exact e

#print axioms rowClosed
#print axioms rowLeast
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
