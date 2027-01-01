import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressPRAModel
import PRALogic.ModelAutomation.PackedRows

/-! Finite composition of actual model-definable relations and PR graphs.
No totality or induction axiom is added: every output carries its literal
first-order formula and exact semantic readback. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.Code Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressModelTerms : Ops M := modelOps parity s
local instance instModelOpenProgressModelTerms : Model M := modelPRA parity s

/-- A finite-arity actual numerical term represented by a definable graph. -/
def modelGraphDef {n : Nat} (f : (Fin n→M)→M) :=
  s.Definable ES HE (fun xs : Fin (n+1)→M=>xs 0=f (xs ∘ Fin.succ))

def substituteDef {n k : Nat} {P : (Fin n→M)→Prop}
    (d : s.Definable ES HE P) (f : Fin n→(Fin k→M)→M)
    (df : ∀ i,modelGraphDef parity s (f i)) :
    s.Definable ES HE (fun xs=>P (fun i=>f i xs)) := by
  let out : Fin n→Fin (k+n) := fun i=>⟨i.val,by omega⟩
  let args : Fin k→Fin (k+n) := fun j=>⟨n+j.val,by omega⟩
  let inner (i : Fin n) : Fin (k+1)→Fin (k+n) := Fin.cases (out i) args
  have D := d.reindex out
  have E := Seed.Definable.finiteConj (s:=s) (eq:=ES) (hEq:=HE) n
    (fun i (xs : Fin (k+n)→M)=>xs (inner i 0)=f i (fun j=>xs (inner i j.succ)))
    (fun i=>(df i).reindex (inner i))
  let Q (xs : Fin (k+n)→M) := P (xs ∘ out) ∧ ∀ i,xs (inner i 0)=f i (fun j=>xs (inner i j.succ))
  have DE : s.Definable ES HE Q := D.conj E
  apply (Seed.Definable.hideFirst (s:=s) (eq:=ES) (hEq:=HE) (n:=k) n DE).congr
  intro xs
  have ho (ys : Fin n→M) : Seed.prefixVec ys xs ∘ out=ys := funext (Seed.prefixVecLeft ys xs)
  have ha (ys : Fin n→M) : (fun j=>Seed.prefixVec ys xs (args j))=xs := funext (Seed.prefixVecRight ys xs)
  constructor
  · rintro ⟨ys,hy⟩
    change Q (Seed.prefixVec ys xs) at hy
    unfold Q at hy
    rw [ho ys] at hy
    have h : ys=fun i=>f i xs := by
      funext i
      have hi := hy.2 i
      change Seed.prefixVec ys xs (out i)=f i (fun j=>Seed.prefixVec ys xs (args j)) at hi
      rw [ha ys] at hi
      exact (Seed.prefixVecLeft ys xs i).symm.trans hi
    rw [h] at hy
    exact hy.1
  · intro hp
    let ys := fun i=>f i xs
    refine ⟨ys,?_⟩
    change Q (Seed.prefixVec ys xs)
    unfold Q
    rw [ho ys]
    refine ⟨hp,?_⟩
    intro i
    change Seed.prefixVec ys xs (out i)=f i (fun j=>Seed.prefixVec ys xs (args j))
    rw [ha ys]
    exact Seed.prefixVecLeft ys xs i

def variableGraph {n : Nat} (i : Fin n) : modelGraphDef parity s (fun xs=>xs i) :=
  ((eqDef parity s).reindex (Fin.cases 0 (fun _=>i.succ) : Fin 2→Fin (n+1))).congr (fun _=>Iff.rfl)

def parameterGraph (n : Nat) (a : M) : modelGraphDef parity s (fun _ : Fin n→M=>a) :=
  (parDef parity s a).reindex (fun _=>0)

def liftGraph {n : Nat} {f : (Fin n→M)→M} (df : modelGraphDef parity s f) :
    modelGraphDef parity s (fun xs : Fin (n+1)→M=>f (xs ∘ Fin.succ)) :=
  (df.reindex (Fin.cases 0 (fun j=>j.succ.succ) : Fin (n+1)→Fin (n+2))).congr (fun _=>Iff.rfl)

def primitiveGraph {n k : Nat} (p : PR k) (f : Fin k→(Fin n→M)→M)
    (df : ∀ i,modelGraphDef parity s (f i)) :
    modelGraphDef parity s (fun xs=>eval p (fun i=>f i xs)) := by
  let g : Fin (k+1)→(Fin (n+1)→M)→M := Fin.cases (fun xs=>xs 0) (fun j xs=>f j (xs∘Fin.succ))
  exact substituteDef parity s (prDefGraph parity s p) g
    (Fin.cases (variableGraph parity s 0) (fun j=>liftGraph parity s (df j)))

/-- A definable numerical expression: a semantic function with the actual
finite formula graph, not a mere unverified function. -/
structure ModelExpr (n : Nat) where
  value : (Fin n→M)→M
  graph : modelGraphDef parity s value

namespace ModelExpr
variable {parity s}
def arg {n : Nat} (j : Fin n) : ModelExpr parity s n :=
  ⟨fun xs=>xs j,variableGraph parity s j⟩
def param {n : Nat} (a : M) : ModelExpr parity s n :=
  ⟨fun _=>a,parameterGraph parity s n a⟩
def pr {n k : Nat} (p : PR k) (args : Fin k→ModelExpr parity s n) : ModelExpr parity s n :=
  ⟨fun xs=>eval p (fun j=>(args j).value xs),primitiveGraph parity s p _ (fun j=>(args j).graph)⟩
def one {n : Nat} (p : PR 1) (a : ModelExpr parity s n) : ModelExpr parity s n :=
  pr p (push a Fin.elim0)
def two {n : Nat} (p : PR 2) (a b : ModelExpr parity s n) : ModelExpr parity s n :=
  pr p (push a (push b Fin.elim0))
def succ {n : Nat} (a : ModelExpr parity s n) : ModelExpr parity s n := one .succ a
def minus {n : Nat} (a b : ModelExpr parity s n) : ModelExpr parity s n := two Aperture.Code.minus b a
def eq {n : Nat} (a b : ModelExpr parity s n) :
    s.Definable ES HE (fun xs=>a.value xs=b.value xs) :=
  substituteDef parity s (eqDef parity s) (push a.value (push b.value Fin.elim0))
    (fun i=>Fin.cases a.graph (fun j=>Fin.cases b.graph (fun k=>Fin.elim0 k) j) i)
def le {n : Nat} (a b : ModelExpr parity s n) :
    s.Definable ES HE (fun xs=>a.value xs≤ₚ b.value xs) :=
  (eq (minus a b) (param Z)).congr (fun _=>Iff.rfl)
def lt {n : Nat} (a b : ModelExpr parity s n) :
    s.Definable ES HE (fun xs=>a.value xs<ₚ b.value xs) := le a.succ b
def unary {n : Nat} (a : ModelExpr parity s n) {P : (Fin 1→M)→Prop}
    (d : s.Definable ES HE P) : s.Definable ES HE (fun xs=>P (push (a.value xs) Fin.elim0)) :=
  (substituteDef parity s d (push a.value Fin.elim0) (fun i=>Fin.cases a.graph (fun j=>Fin.elim0 j) i)).congr (fun xs=>by
    have he : (fun i=>push a.value Fin.elim0 i xs)=push (a.value xs) Fin.elim0 := funext (fun i=>Fin.cases rfl (fun j=>Fin.elim0 j) i)
    rw [he])
def binary {n : Nat} (a b : ModelExpr parity s n) {P : (Fin 2→M)→Prop}
    (d : s.Definable ES HE P) : s.Definable ES HE (fun xs=>P (push (a.value xs) (push (b.value xs) Fin.elim0))) :=
  (substituteDef parity s d (push a.value (push b.value Fin.elim0)) (fun i=>Fin.cases a.graph (fun j=>Fin.cases b.graph (fun k=>Fin.elim0 k) j) i)).congr (fun xs=>by
    have he : (fun i=>push a.value (push b.value Fin.elim0) i xs)=push (a.value xs) (push (b.value xs) Fin.elim0) := funext (fun i=>Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i)
    rw [he])
end ModelExpr

theorem definableInduction (P : M→Prop) (d : s.Definable ES HE (fun xs : Fin 1→M=>P (xs 0)))
    (h0 : P Z) (hs : ∀ x,P x→P (S x)) : ∀ x,P x := by
  have hz : (Z : M)=s.zero ES HE := modelZero parity s Fin.elim0
  have hn (x : M) : S x=s.successor ES HE x := modelSucc parity s (push x Fin.elim0)
  have de (x : M) : s.Eval ES HE d.formula (Seed.bindEnv x d.params)↔P x := by
    have e : Seed.bindEnv x d.params=s.envPrefix ES HE (fun _ : Fin 1=>x) d.params := by
      funext i
      cases i with
      | zero=>rfl
      | succ n=>
        change d.params n=_
        simpa [Nat.add_comm] using (s.envPrefixParam ES HE (fun _ : Fin 1=>x) d.params n).symm
    rw [e]
    exact d.exact _
  intro x
  apply (de x).mp
  apply s.evalInduction ES HE d.formula d.params
  · exact (de _).mpr (hz ▸ h0)
  · intro y hy
    exact (de _).mpr (hn y ▸ hs y ((de y).mp hy))

#print axioms substituteDef
#print axioms primitiveGraph
#print axioms definableInduction
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
