import ParameterFreeReadersCoding.OracleReverseValid
import ParameterFreeReadersCoding.OracleTaskSubtree
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates.ND (Derives hyp andIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool} {i j lt eq oracle : Nat} {F : Formula}

noncomputable def reverseConjLeft (b : OracleReverseBank B truth i j lt eq oracle F) (tag : Nat) (A C : Formula)
    (ht : (tag,.conj A C)∈oracleTasks 1 F) (d : ReverseValid b (tag+1) A)
    (r e k x : NTerm) :
    Derives B truth (reverseBase b r e k x tag) (envEvalOracle A oracle (canonicalOracle i lt b.rel r) e) := by
  apply b.withEntry r e (tag+1) (by simp [reverseBase])
  rw [reverseEvalShift,reverseEvalShift,reverseBaseRename,reverseBaseRename]
  let r₂:=shiftT2 r; let e₂:=shiftT2 e; let k₂:=shiftT2 k; let x₂:=shiftT2 x
  let l : NTerm:=.var 1; let y : NTerm:=.var 0
  let Γ:=tableCell i lt b.rel r₂ l y::keyGraph (tag+1) e₂ l::reverseBase b r₂ e₂ k₂ x₂ tag
  change Derives B truth Γ (envEvalOracle A oracle (canonicalOracle i lt b.rel r₂) e₂)
  have ha := b.conjLeft r₂ e₂ k₂ x₂ l y tag A C ht
    (Γ:=Γ) (by simp [Γ,reverseBase]) (by simp [Γ,reverseBase])
    (hyp (by simp [Γ,reverseBase])) (hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    (hyp (by simp [Γ,reverseBase])) (hyp List.mem_cons_self) (hyp (by simp [Γ,reverseBase]))
  exact reverseUse b (tag+1) A d r₂ e₂ l y (by simp [Γ,reverseBase]) (by simp [Γ,reverseBase])
    (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (hyp List.mem_cons_self) ha

noncomputable def reverseConjRight (b : OracleReverseBank B truth i j lt eq oracle F) (tag : Nat) (A C : Formula)
    (ht : (tag,.conj A C)∈oracleTasks 1 F) (d : ReverseValid b (tag+1+oracleNodeCount A) C)
    (r e k x : NTerm) :
    Derives B truth (reverseBase b r e k x tag) (envEvalOracle C oracle (canonicalOracle i lt b.rel r) e) := by
  apply b.withEntry r e (tag+1+oracleNodeCount A) (by simp [reverseBase])
  rw [reverseEvalShift,reverseEvalShift,reverseBaseRename,reverseBaseRename]
  let r₂:=shiftT2 r; let e₂:=shiftT2 e; let k₂:=shiftT2 k; let x₂:=shiftT2 x
  let l : NTerm:=.var 1; let y : NTerm:=.var 0
  let Γ:=tableCell i lt b.rel r₂ l y::keyGraph (tag+1+oracleNodeCount A) e₂ l::reverseBase b r₂ e₂ k₂ x₂ tag
  change Derives B truth Γ (envEvalOracle C oracle (canonicalOracle i lt b.rel r₂) e₂)
  have ha := b.conjRight r₂ e₂ k₂ x₂ l y tag A C ht
    (Γ:=Γ) (by simp [Γ,reverseBase]) (by simp [Γ,reverseBase])
    (hyp (by simp [Γ,reverseBase])) (hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    (hyp (by simp [Γ,reverseBase])) (hyp List.mem_cons_self) (hyp (by simp [Γ,reverseBase]))
  exact reverseUse b (tag+1+oracleNodeCount A) C d r₂ e₂ l y (by simp [Γ,reverseBase]) (by simp [Γ,reverseBase])
    (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (hyp List.mem_cons_self) ha

noncomputable def reverseConj (b : OracleReverseBank B truth i j lt eq oracle F) (tag : Nat) (A C : Formula)
    (ht : (tag,.conj A C)∈oracleTasks 1 F) (dA : ReverseValid b (tag+1) A)
    (dC : ReverseValid b (tag+1+oracleNodeCount A) C) : ReverseValid b tag (.conj A C) :=
  fun r e k x=>andIntro (reverseConjLeft b tag A C ht dA r e k x)
    (reverseConjRight b tag A C ht dC r e k x)

#print axioms reverseConj
end ParameterFreeReaders.Buchholz.ID.ND
