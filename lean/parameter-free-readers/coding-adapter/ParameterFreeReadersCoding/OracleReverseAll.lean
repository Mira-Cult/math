import ParameterFreeReadersCoding.OracleReverseDisj
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (envConsPR)
open Candidates.ND (Derives hyp)
variable {B : Bank} {truth : Nat→List Nat→Bool} {i j lt eq oracle : Nat} {F : Formula}

noncomputable def reverseAll (b : OracleReverseBank B truth i j lt eq oracle F) (tag : Nat) (C : Formula)
    (ht : (tag,.all C)∈oracleTasks 1 F) (d : ReverseValid b (tag+1) C) : ReverseValid b tag (.all C) := by
  intro r e k x
  apply oracleAllIntro
  rw [canonicalOracleShift _ _ _ b.relScope,canonicalOracleShift _ _ _ b.relScope,
    reverseBaseRename,reverseBaseRename]
  let r₂:=shiftT2 r; let e₂:=shiftT2 e; let k₂:=shiftT2 k; let x₂:=shiftT2 x
  let Γ₁:=graphAtom envConsPR [.var 1,e₂] (.var 0)::reverseBase b r₂ e₂ k₂ x₂ tag
  change Derives B truth Γ₁ (envEvalOracle C oracle (canonicalOracle i lt b.rel r₂) (.var 0))
  apply b.withEntry r₂ (.var 0) (tag+1) (by simp [Γ₁,reverseBase])
  rw [reverseEvalShift,reverseEvalShift]
  simp only [Γ₁,List.map_cons,graphRename,reverseBaseRename]
  let r₄:=shiftT2 r₂; let e₄:=shiftT2 e₂; let k₄:=shiftT2 k₂; let x₄:=shiftT2 x₂
  let a : NTerm:=.var 3; let e' : NTerm:=.var 2
  let l : NTerm:=.var 1; let y : NTerm:=.var 0
  let Γ:=tableCell i lt b.rel r₄ l y::keyGraph (tag+1) e' l::
    graphAtom envConsPR [a,e₄] e'::reverseBase b r₄ e₄ k₄ x₄ tag
  change Derives B truth Γ (envEvalOracle C oracle (canonicalOracle i lt b.rel r₄) e')
  have ha:=b.allChild r₄ e₄ k₄ x₄ a e' l y tag C ht (Γ:=Γ)
    (by simp [Γ,reverseBase]) (by simp [Γ,reverseBase]) (hyp (by simp [Γ,reverseBase]))
    (hyp (by simp [Γ,reverseBase])) (hyp (by simp [Γ,reverseBase]))
    (hyp (by simp [Γ,reverseBase])) (hyp List.mem_cons_self) (hyp (by simp [Γ,reverseBase]))
  exact reverseUse b (tag+1) C d r₄ e' l y (by simp [Γ,reverseBase]) (by simp [Γ,reverseBase])
    (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (hyp List.mem_cons_self) ha

#print axioms reverseAll
end ParameterFreeReaders.Buchholz.ID.ND
