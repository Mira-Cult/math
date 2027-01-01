import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressModelTerms

/-! Row-support laws for actual definable formulas. The proofs track
existing formula constructors rather than regenerate any definitions. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
variable {V : Type} {B : Bank} {truth : V→Nat→List Nat→Bool}
variable (s : Seed B truth) (eq : Nat)
variable (hEq : ∀ v x y,truth v eq [x,y]=true ↔ x=y)
local notation "M" => s.Carrier eq hEq
noncomputable section
namespace DefScope
open Definable
variable {s eq hEq} {n k m : Nat} {P Q : (Fin n→s.Carrier eq hEq)→Prop}

theorem lowerCongr (d : s.Definable eq hEq P) (e : ∀ xs,P xs↔Q xs) :
    (d.congr e).formula.lower m ↔ d.formula.lower m := Iff.rfl

theorem lowerNeg (d : s.Definable eq hEq P) :
    d.neg.formula.lower m ↔ d.formula.lower m := Formula.lower_neg _ _

theorem lowerReindex (d : s.Definable eq hEq P) (f : Fin n→Fin k) :
    (d.reindex f).formula.lower m ↔ d.formula.lower m :=
  Formula.lower_rename _ _ _

theorem lowerConj (d : s.Definable eq hEq P) (e : s.Definable eq hEq Q) :
    (d.conj e).formula.lower m ↔ d.formula.lower m ∧ e.formula.lower m :=
  and_congr (Formula.lower_rename _ _ _) (Formula.lower_rename _ _ _)

theorem lowerDisj (d : s.Definable eq hEq P) (e : s.Definable eq hEq Q) :
    (d.disj e).formula.lower m ↔ d.formula.lower m ∧ e.formula.lower m :=
  and_congr (Formula.lower_rename _ _ _) (Formula.lower_rename _ _ _)

theorem lowerEx {P : (Fin (n+1)→s.Carrier eq hEq)→Prop} (d : s.Definable eq hEq P) :
    d.ex.formula.lower m ↔ d.formula.lower m := Iff.rfl

theorem lowerAll {P : (Fin (n+1)→s.Carrier eq hEq)→Prop} (d : s.Definable eq hEq P) :
    d.all.formula.lower m ↔ d.formula.lower m := Iff.rfl

theorem lowerFiniteConj (k : Nat) (P : Fin k→(Fin n→s.Carrier eq hEq)→Prop)
    (ds : ∀ i,s.Definable eq hEq (P i)) (h : ∀ i,(ds i).formula.lower m) :
    (finiteConj k P ds).formula.lower m := by
  induction k with
  | zero=>trivial
  | succ k ih =>
    rw [finiteConj,lowerCongr,lowerConj]
    exact ⟨h 0,ih _ _ (fun i=>h i.succ)⟩

theorem lowerHideFirst (k : Nat) {P : (Fin (n+k)→s.Carrier eq hEq)→Prop} (d : s.Definable eq hEq P)
    (h : d.formula.lower m) : (hideFirst k d).formula.lower m := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [hideFirst,lowerCongr]
    exact ih d.ex h

end DefScope
end
end ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed

namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.Code Aperture.PRA UniformHenkin
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressDefinableScope : Ops M := modelOps parity s
local instance instModelOpenProgressDefinableScope : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE

theorem lowerSubstitute {n k m : Nat} {P : (Fin n→M)→Prop}
    (d : D P) (f : Fin n→(Fin k→M)→M)
    (df : ∀ i,modelGraphDef parity s (f i))
    (hd : d.formula.lower m) (hf : ∀ i,(df i).formula.lower m) :
    (substituteDef parity s d f df).formula.lower m := by
  unfold substituteDef
  erw [Seed.DefScope.lowerCongr]
  apply Seed.DefScope.lowerHideFirst
  erw [Seed.DefScope.lowerConj,Seed.DefScope.lowerReindex]
  refine ⟨hd,Seed.DefScope.lowerFiniteConj _ _ _ ?_⟩
  intro i
  erw [Seed.DefScope.lowerReindex]
  exact hf i

theorem lowerVariableGraph {n m : Nat} (i : Fin n) :
    (variableGraph parity s i).formula.lower m := by
  unfold variableGraph
  erw [Seed.DefScope.lowerCongr,Seed.DefScope.lowerReindex]
  trivial

theorem lowerParameterGraph {n m : Nat} (a : M) :
    (parameterGraph parity s n a).formula.lower m := by
  unfold parameterGraph
  erw [Seed.DefScope.lowerReindex]
  trivial

theorem lowerLiftGraph {n m : Nat} {f : (Fin n→M)→M} (d : modelGraphDef parity s f)
    (h : d.formula.lower m) : (liftGraph parity s d).formula.lower m := by
  unfold liftGraph
  erw [Seed.DefScope.lowerCongr,Seed.DefScope.lowerReindex]
  exact h

theorem lowerPrimitiveGraph {n k m : Nat} (p : PR k)
    (f : Fin k→(Fin n→M)→M) (df : ∀ i,modelGraphDef parity s (f i))
    (h : ∀ i,(df i).formula.lower m) :
    (primitiveGraph parity s p f df).formula.lower m := by
  unfold primitiveGraph
  apply lowerSubstitute parity s _ _ _
  · trivial
  · intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact lowerVariableGraph parity s _
    · exact lowerLiftGraph parity s _ (h j)

namespace ModelExpr
variable {parity s}
def Scoped {n : Nat} (a : ModelExpr parity s n) (m : Nat) : Prop := a.graph.formula.lower m

theorem scopedArg {n m : Nat} (j : Fin n) : Scoped (arg (parity:=parity) (s:=s) j) m :=
  lowerVariableGraph parity s j

theorem scopedParam {n m : Nat} (a : M) : Scoped (param (parity:=parity) (s:=s) (n:=n) a) m :=
  lowerParameterGraph parity s a

theorem scopedPR {n k m : Nat} (p : PR k) (args : Fin k→ModelExpr parity s n)
    (h : ∀ i,Scoped (args i) m) : Scoped (pr p args) m :=
  lowerPrimitiveGraph parity s p _ _ h

theorem scopedOne {n m : Nat} (p : PR 1) (a : ModelExpr parity s n) (h : Scoped a m) : Scoped (one p a) m := by
  apply scopedPR
  intro i
  exact Fin.cases h (fun j=>Fin.elim0 j) i

theorem scopedTwo {n m : Nat} (p : PR 2) (a b : ModelExpr parity s n)
    (ha : Scoped a m) (hb : Scoped b m) : Scoped (two p a b) m := by
  apply scopedPR
  intro i
  exact Fin.cases ha (fun j=>Fin.cases hb (fun k=>Fin.elim0 k) j) i

theorem scopedSucc {n m : Nat} (a : ModelExpr parity s n) (h : Scoped a m) : Scoped a.succ m := scopedOne _ _ h

theorem scopedMinus {n m : Nat} (a b : ModelExpr parity s n) (ha : Scoped a m) (hb : Scoped b m) :
    Scoped (minus a b) m := scopedTwo _ _ _ hb ha

theorem lowerEq {n m : Nat} (a b : ModelExpr parity s n) (ha : Scoped a m) (hb : Scoped b m) :
    (a.eq b).formula.lower m := by
  unfold ModelExpr.eq
  apply lowerSubstitute parity s _ _ _
  · trivial
  · intro i
    exact Fin.cases ha (fun j=>Fin.cases hb (fun k=>Fin.elim0 k) j) i

theorem lowerLe {n m : Nat} (a b : ModelExpr parity s n) (ha : Scoped a m) (hb : Scoped b m) :
    (a.le b).formula.lower m := by
  unfold ModelExpr.le
  erw [Seed.DefScope.lowerCongr]
  exact lowerEq _ _ (scopedMinus _ _ ha hb) (scopedParam _)

theorem lowerLt {n m : Nat} (a b : ModelExpr parity s n) (ha : Scoped a m) (hb : Scoped b m) :
    (a.lt b).formula.lower m := lowerLe _ _ (scopedSucc _ ha) hb

theorem lowerUnary {n m : Nat} (a : ModelExpr parity s n) {P : (Fin 1→M)→Prop}
    (d : s.Definable ES HE P) (ha : Scoped a m) (hd : d.formula.lower m) :
    (a.unary d).formula.lower m := by
  unfold ModelExpr.unary
  erw [Seed.DefScope.lowerCongr]
  apply lowerSubstitute parity s _ _ _ hd
  intro i
  exact Fin.cases ha (fun j=>Fin.elim0 j) i

theorem lowerBinary {n m : Nat} (a b : ModelExpr parity s n) {P : (Fin 2→M)→Prop}
    (d : s.Definable ES HE P) (ha : Scoped a m) (hb : Scoped b m) (hd : d.formula.lower m) :
    (a.binary b d).formula.lower m := by
  unfold ModelExpr.binary
  erw [Seed.DefScope.lowerCongr]
  apply lowerSubstitute parity s _ _ _ hd
  intro i
  exact Fin.cases ha (fun j=>Fin.cases hb (fun k=>Fin.elim0 k) j) i
end ModelExpr

#print axioms lowerSubstitute
#print axioms ModelExpr.lowerBinary
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
