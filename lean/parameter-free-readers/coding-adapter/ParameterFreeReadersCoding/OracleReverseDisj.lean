import ParameterFreeReadersCoding.OracleReverseConj
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates.ND (Derives hyp andRight orLeft orRight orElim)
variable {B : Bank} {truth : Nat→List Nat→Bool} {i j lt eq oracle : Nat} {F : Formula}

theorem keyRename (tag : Nat) (e k : NTerm) :
    (keyGraph tag e k).rename Nat.succ=keyGraph tag (e.rename Nat.succ) (k.rename Nat.succ) := by
  unfold keyGraph; rw [graphRename]; rfl

noncomputable def reverseDisj (b : OracleReverseBank B truth i j lt eq oracle F) (tag : Nat) (A C : Formula)
    (ht : (tag,.disj A C)∈oracleTasks 1 F) (dA : ReverseValid b (tag+1) A)
    (dC : ReverseValid b (tag+1+oracleNodeCount A) C) : ReverseValid b tag (.disj A C) := by
  intro r e k x
  apply b.withEntry r e (tag+1) (by simp [reverseBase])
  rw [reverseEvalShift,reverseEvalShift,reverseBaseRename,reverseBaseRename]
  let r₂:=shiftT2 r; let e₂:=shiftT2 e; let k₂:=shiftT2 k; let x₂:=shiftT2 x
  let Γ₁:=tableCell i lt b.rel r₂ (.var 1) (.var 0)::keyGraph (tag+1) e₂ (.var 1)::reverseBase b r₂ e₂ k₂ x₂ tag
  change Derives B truth Γ₁ (envEvalOracle (.disj A C) oracle (canonicalOracle i lt b.rel r₂) e₂)
  apply b.withEntry r₂ e₂ (tag+1+oracleNodeCount A) (by simp [Γ₁,reverseBase])
  rw [reverseEvalShift,reverseEvalShift]
  simp only [Γ₁,List.map_cons,tableCellRename _ _ _ b.relScope,keyRename,reverseBaseRename]
  let r₄:=shiftT2 r₂; let e₄:=shiftT2 e₂; let k₄:=shiftT2 k₂; let x₄:=shiftT2 x₂
  let l : NTerm:=.var 3; let y : NTerm:=.var 2
  let m : NTerm:=.var 1; let z : NTerm:=.var 0
  let Γ:=tableCell i lt b.rel r₄ m z::keyGraph (tag+1+oracleNodeCount A) e₄ m::
    tableCell i lt b.rel r₄ l y::keyGraph (tag+1) e₄ l::reverseBase b r₄ e₄ k₄ x₄ tag
  change Derives B truth Γ (envEvalOracle (.disj A C) oracle (canonicalOracle i lt b.rel r₄) e₄)
  have hd:=b.disjBranch r₄ e₄ k₄ x₄ l y m z tag A C ht (Γ:=Γ)
    (by simp [Γ,reverseBase]) (by simp [Γ,reverseBase])
    (hyp (by simp [Γ,reverseBase])) (hyp (by simp [Γ,reverseBase])) (hyp (by simp [Γ,reverseBase]))
    (hyp (by simp [Γ,reverseBase])) (hyp (by simp [Γ,reverseBase])) (hyp List.mem_cons_self)
    (hyp (by simp [Γ,reverseBase]))
  rw [envOracleDisj]
  apply orElim hd
  · apply orLeft
    exact reverseUse b (tag+1) A dA r₄ e₄ l y (by simp [Γ,reverseBase]) (by simp [Γ,reverseBase])
      (hyp (by simp [Γ,reverseBase])) (hyp (by simp [Γ,reverseBase])) (andRight (hyp List.mem_cons_self))
  · apply orRight
    exact reverseUse b (tag+1+oracleNodeCount A) C dC r₄ e₄ m z (by simp [Γ,reverseBase]) (by simp [Γ,reverseBase])
      (hyp (by simp [Γ,reverseBase])) (hyp (by simp [Γ,reverseBase])) (andRight (hyp List.mem_cons_self))

#print axioms reverseDisj
end ParameterFreeReaders.Buchholz.ID.ND
