import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressPRAEquations
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressDefinableFinite
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge UniformHenkin
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressPRADefinable : Aperture.PRA.Ops M := modelOps parity s

def graphDef {n : Nat} (f : (Fin n→M)→M) : Type :=
  s.Definable ES HE (fun xs : Fin (n+1)→M=>xs 0=f (fun i=>xs i.succ))

def prDefGraph {n : Nat} (p : PR n) : graphDef parity s (modelEval parity s p) := by
  refine ⟨graphAtom p (varsFrom 1 n) (.var 0),fun _=>s.zero ES HE,?_⟩
  intro xs
  let ρ := s.envPrefix ES HE xs (fun _=>s.zero ES HE)
  have h : (varsFrom 1 n).map (fun t=>s.termValue ES HE t ρ)=List.ofFn (fun i=>xs i.succ) := by
    unfold varsFrom
    rw [List.map_ofFn]
    congr 1
    funext i
    change s.termValue ES HE (.var (1+i.val)) ρ=xs i.succ
    rw [s.termValueVar]
    have e : 1+i.val<n+1 := by omega
    exact (s.envPrefixArg ES HE xs _ ⟨1+i.val,e⟩).trans (congrArg xs (Fin.ext (by simp; omega)))
  change s.Eval ES HE (graphAtom p (varsFrom 1 n) (.var 0)) ρ↔_
  rw [evalGraphAtom parity s p _ _ ρ _ h,s.termValueVar]
  have e : ρ 0=xs 0:=s.envPrefixArg ES HE xs _ 0
  rw [e]
  exact modelEvalGraph parity s _ _ _

def eqDef : s.Definable ES HE (fun xs : Fin 2→M=>xs 0=xs 1) := by
  refine ⟨.arith ES [.var 0,.var 1] true,fun _=>s.zero ES HE,?_⟩
  intro xs
  rw [s.evalArith]
  simp only [List.map_cons,List.map_nil,s.termValueVar]
  rw [s.arithEq]
  have h0 := s.envPrefixArg ES HE xs (fun _=>s.zero ES HE) 0
  have h1 := s.envPrefixArg ES HE xs (fun _=>s.zero ES HE) 1
  change s.envPrefix ES HE xs _ 0=xs 0 at h0
  change s.envPrefix ES HE xs _ 1=xs 1 at h1
  rw [h0,h1]

def parDef (a : M) : graphDef parity s (fun _ : Fin 1→M=>a) := by
  refine ⟨.arith ES [.var 0,.var 2] true,fun _=>a,?_⟩
  intro xs
  rw [s.evalArith]
  simp only [List.map_cons,List.map_nil,s.termValueVar]
  rw [s.arithEq]
  have h0 := s.envPrefixArg ES HE xs (fun _=>a) 0
  have h2 := s.envPrefixParam ES HE xs (fun _=>a) 0
  change s.envPrefix ES HE xs _ 0=xs 0 at h0
  change s.envPrefix ES HE xs _ 2=a at h2
  rw [h0,h2]

def argDef : graphDef parity s (fun xs : Fin 1→M=>xs 0) := eqDef parity s

/-- First-order graph definitions are closed under finite PR composition
with arbitrary already definable arguments and number parameters. -/
def callDef {n : Nat} (p : PR n) (g : Fin n→M→M)
    (d : ∀ i,graphDef parity s (fun xs : Fin 1→M=>g i (xs 0))) :
    graphDef parity s (fun xs : Fin 1→M=>modelEval parity s p (fun i=>g i (xs 0))) := by
  let outer : Fin (n+1)→Fin (2+n) :=
    Fin.cases ⟨n,by omega⟩ (fun i=>⟨i.val,by omega⟩)
  let inner (i : Fin n) : Fin 2→Fin (2+n) :=
    Fin.cases ⟨i.val,by omega⟩ (fun _=>⟨n+1,by omega⟩)
  have D := (prDefGraph parity s p).reindex outer
  have E := UniformHenkin.Seed.Definable.finiteConj (s:=s) (eq:=ES) (hEq:=HE) n
    (fun i (xs : Fin (2+n)→M)=>xs (inner i 0)=g i (xs (inner i 1)))
    (fun i=>(d i).reindex (inner i))
  let Q (xs : Fin (2+n)→M) := xs (outer 0)=modelEval parity s p (fun i=>xs (outer i.succ))
    ∧ ∀ i,xs (inner i 0)=g i (xs (inner i 1))
  have DE : s.Definable ES HE Q := D.conj E
  let H := UniformHenkin.Seed.Definable.hideFirst (s:=s) (eq:=ES) (hEq:=HE) (n:=2) n DE
  apply H.congr
  intro xs
  constructor
  · rintro ⟨ys,hy⟩
    change Q (Seed.prefixVec ys xs) at hy
    have h0 : Seed.prefixVec ys xs (outer 0)=xs 0 := by
      exact Seed.prefixVecRight ys xs (0:Fin 2)
    have ho (i : Fin n) : Seed.prefixVec ys xs (outer i.succ)=ys i := by
      exact Seed.prefixVecLeft ys xs i
    have hi (i : Fin n) : Seed.prefixVec ys xs (inner i 0)=ys i := by
      exact Seed.prefixVecLeft ys xs i
    have hi' (i : Fin n) : Seed.prefixVec ys xs (inner i 1)=xs 1 := by
      exact Seed.prefixVecRight ys xs (1:Fin 2)
    unfold Q at hy
    rw [h0] at hy
    have hys : ys=fun i=>g i (xs 1) := by
      funext i
      have h := hy.2 i
      rwa [hi,hi'] at h
    have harg : (fun i=>Seed.prefixVec ys xs (outer i.succ))=ys := funext ho
    rw [harg,hys] at hy
    exact hy.1
  · intro h
    let ys := fun i=>g i (xs 1)
    refine ⟨ys,?_⟩
    change Q (Seed.prefixVec ys xs)
    unfold Q
    have h0 : Seed.prefixVec ys xs (outer 0)=xs 0 := by
      exact Seed.prefixVecRight ys xs (0:Fin 2)
    have ho (i : Fin n) : Seed.prefixVec ys xs (outer i.succ)=ys i := Seed.prefixVecLeft ys xs i
    have he : (fun i=>Seed.prefixVec ys xs (outer i.succ))=ys := funext ho
    rw [h0,he]
    refine ⟨h,?_⟩
    intro i
    have hi : Seed.prefixVec ys xs (inner i 0)=ys i := Seed.prefixVecLeft ys xs i
    have hi' : Seed.prefixVec ys xs (inner i 1)=xs 1 := Seed.prefixVecRight ys xs (1:Fin 2)
    rw [hi,hi']

theorem termDef {f : M→M} (h : Aperture.PRA.Term f) :
    Nonempty (graphDef parity s (fun xs : Fin 1→M=>f (xs 0))) := by
  induction h with
  | arg => exact ⟨argDef parity s⟩
  | par x => exact ⟨parDef parity s x⟩
  | @call n p a h ih =>
    change Nonempty (graphDef parity s (fun xs : Fin 1→M=>modelEval parity s p (a (xs 0))))
    exact ⟨callDef parity s p (fun i x=>a x i) (fun i=>Classical.choice (ih i))⟩

#print axioms callDef
#print axioms termDef
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
