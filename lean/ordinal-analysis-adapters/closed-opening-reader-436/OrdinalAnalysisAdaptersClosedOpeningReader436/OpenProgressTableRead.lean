import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeRows
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemNodes
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge Aperture.PRA UniformHenkin PRSource
open Aperture.Graded.Port.Numerical
open L2Logic.Pi11CA0.Tests (Layer)
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressTableRead : Ops M := modelOps parity s
local instance instModelOpenProgressTableRead : Model M := modelPRA parity s

local notation "mAt1" => @Aperture.PRA.at1 M (modelOps parity s)

def evalUnary (F : Formula) (x : M) : Prop :=
  s.Eval ES HE F (Seed.bindEnv x (fun _=>s.zero ES HE))

theorem evalUnaryAgree (F : Formula) (hF : ∀ j∈F.free,j=0) (x : M) (ρ : Nat→M) :
    s.Eval ES HE F (Seed.bindEnv x ρ) ↔ evalUnary parity s F x := by
  unfold evalUnary
  rw [←s.evalWithOriginal ES HE 0,←s.evalWithOriginal ES HE 0]
  apply evalWithFreeAgree parity s
  intro j hj
  rw [hF j hj]
  rfl

theorem tableGuardRead (l : Layer) (k : Nat) (F : Formula)
    (hF : ∀ j∈F.free,j=0) (x : M) :
    evalUnary parity s (tableGuard l k F) x ↔
    ∀ a : M,x=mAt1 (Layers.address l k (.proj 0 : PR 1)) a→evalUnary parity s F a := by
  unfold evalUnary tableGuard
  rw [s.evalAll]
  apply forall_congr'
  intro a
  rw [s.evalDisj,s.evalNeg]
  rw [←s.evalWithOriginal ES HE 0]
  rw [Skolem.graph1Read parity s]
  simp only [s.termValueVar,Seed.bindEnv]
  rw [evalUnaryAgree parity s F hF]
  exact ⟨fun h hx=>h.resolve_left (fun hn=>hn hx),fun h=>Classical.em _ |>.elim (fun he=>Or.inr (h he)) Or.inl⟩

theorem rootTestRead (i k : Nat) (a : M) :
    evalUnary parity s (rootTest i k) a↔s.rowRel ES HE i (mAt1 (Skolem.rootPR k) a) := by
  unfold evalUnary rootTest
  rw [s.evalEx]
  have he (z : M) : s.Eval ES HE (.conj (graphBody (Skolem.rootPR k) [.var 0]) (.row i (.var 0) true))
      (Seed.bindEnv z (Seed.bindEnv a (fun _=>s.zero ES HE)))↔
      z=mAt1 (Skolem.rootPR k) a ∧ s.rowRel ES HE i z := by
    rw [s.evalConj,s.evalRow]
    have e : s.Eval ES HE (graphBody (Skolem.rootPR k) [.var 0])
        (Seed.bindEnv z (Seed.bindEnv a (fun _=>s.zero ES HE)))↔z=mAt1 (Skolem.rootPR k) a := by
      rw [←s.evalWithOriginal ES HE 0]
      change s.evalWith ES HE 0 (s.rowRel ES HE 0) (graphAtom (Skolem.rootPR k) [.var 1] (.var 0)) _ ↔ _
      rw [Skolem.graph1Read parity s]
      simp only [s.termValueVar,Seed.bindEnv]
      rfl
    rw [e,s.termValueVar]
    rfl
  simp only [he,exists_eq_left]

theorem tableRowsRead (l : Layer) (i k count : Nat) (x : M) :
    evalUnary parity s (tableRows l i k count) x ↔
    ∀ j<count,∀ a : M,x=mAt1 (Layers.address l (k+j) (.proj 0 : PR 1)) a→
      s.rowRel ES HE i (mAt1 (Skolem.rootPR (k+j)) a) := by
  induction count generalizing k with
  | zero =>
    unfold tableRows evalUnary
    rw [s.evalDisj,s.evalArith,s.evalArithNeg]
    exact ⟨fun _ j hj=>False.elim (Nat.not_lt_zero _ hj),fun _=>Classical.em _⟩
  | succ count ih =>
    change evalUnary parity s (.conj (tableGuard l k (rootTest i k)) (tableRows l i (k+1) count)) x ↔ _
    rw [show evalUnary parity s (.conj (tableGuard l k (rootTest i k)) (tableRows l i (k+1) count)) x ↔
      evalUnary parity s (tableGuard l k (rootTest i k)) x ∧ evalUnary parity s (tableRows l i (k+1) count) x from s.evalConj ES HE _ _ _]
    rw [tableGuardRead parity s l k (rootTest i k) (rootTestUnary i k),ih]
    simp only [rootTestRead parity s]
    constructor
    · rintro ⟨h0,hrest⟩ j hj
      cases j with
      | zero=>exact h0
      | succ j=>
        have e : k+(j+1)=k+1+j := by omega
        rw [e]
        exact hrest j (by omega)
    · intro h
      refine ⟨h 0 (Nat.zero_lt_succ _),?_⟩
      intro j hj
      have e : k+1+j=k+(j+1) := by omega
      rw [e]
      exact h (j+1) (by omega)

theorem nextTableRead (l : Layer) (i : Nat) (F : Formula)
    (hF : ∀ j∈F.free,j=0) (x : M) :
    evalUnary parity s (nextTable l i F) x ↔
    (∀ a : M,x=mAt1 (Layers.address l 0 (.proj 0 : PR 1)) a→evalUnary parity s F a) ∧
    (∀ j<l.ps.length,∀ a : M,x=mAt1 (Layers.address l (j+1) (.proj 0 : PR 1)) a→
      s.rowRel ES HE i (mAt1 (Skolem.rootPR (j+1)) a)) := by
  rw [show evalUnary parity s (nextTable l i F) x ↔
    evalUnary parity s (tableGuard l 0 F) x ∧ evalUnary parity s (tableRows l i 1 l.ps.length) x from s.evalConj ES HE _ _ _]
  rw [tableGuardRead parity s l 0 F hF,tableRowsRead]
  simp [Nat.add_comm]

#print axioms nextTableRead
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress
