import ParameterFreeReadersCoding.OracleReverseEx
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (withGraph)
open Candidates.ND (Derives hyp)
variable {B : Bank} {truth : Nat→List Nat→Bool} {i j lt eq oracle : Nat} {F : Formula}

noncomputable def reverseOther (b : OracleReverseBank B truth i j lt eq oracle F) (tag : Nat) (C : Formula)
    (ht : (tag,C)∈oracleTasks 1 F)
    (hc : ⟨[(.var 1,.var 2)], Candidates.ND.imp (keyGraph tag (.var 0) (.var 1))
      (Candidates.ND.imp (active lt (.var 2)) (envEval C (.var 0)))⟩∈oracleNodeClauses lt eq oracle tag C)
    (h : ∀ W e,envEvalOracle C oracle W e=envEval C e) : ReverseValid b tag C := by
  intro r e k x
  rw [h]
  exact b.otherLiteral r e k x tag C ht hc (by simp [reverseBase]) (by simp [reverseBase])
    (hyp (by simp [reverseBase])) (hyp (by simp [reverseBase])) (hyp (by simp [reverseBase]))

noncomputable def reverseOracle (b : OracleReverseBank B truth i j lt eq oracle F) (tag : Nat) (t : NTerm) (sign : Bool)
    (ht : (tag,.row oracle t sign)∈oracleTasks 1 F) : ReverseValid b tag (.row oracle t sign) := by
  intro r e k x
  apply withGraph b.parity (envTermPR t) [e] rfl
  rw [reverseEvalShift,reverseBaseRename]
  let r₁:=r.rename Nat.succ; let e₁:=e.rename Nat.succ; let k₁:=k.rename Nat.succ; let x₁:=x.rename Nat.succ
  let Γ₁:=graphAtom (envTermPR t) [e₁] (.var 0)::reverseBase b r₁ e₁ k₁ x₁ tag
  change Derives B truth Γ₁ (envEvalOracle (.row oracle t sign) oracle (canonicalOracle i lt b.rel r₁) e₁)
  apply b.withEntry r₁ (.var 0) 0 (by simp [Γ₁,reverseBase])
  rw [reverseEvalShift,reverseEvalShift]
  simp only [Γ₁,List.map_cons,graphRename,reverseBaseRename]
  let r₃:=shiftT2 r₁; let e₃:=shiftT2 e₁; let k₃:=shiftT2 k₁; let x₃:=shiftT2 x₁
  let a : NTerm:=.var 2; let l : NTerm:=.var 1; let y : NTerm:=.var 0
  let Γ:=tableCell i lt b.rel r₃ l y::keyGraph 0 a l::graphAtom (envTermPR t) [e₃] a::reverseBase b r₃ e₃ k₃ x₃ tag
  change Derives B truth Γ (envEvalOracle (.row oracle t sign) oracle (canonicalOracle i lt b.rel r₃) e₃)
  have hG : Derives B truth Γ (graphAtom (envTermPR t) [e₃] a):=hyp (by simp [Γ,reverseBase])
  have hL : Derives B truth Γ (keyGraph 0 a l):=hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hy : Derives B truth Γ (tableCell i lt b.rel r₃ l y):=hyp List.mem_cons_self
  have hd:=b.oracleLiteral r₃ e₃ k₃ x₃ a l y tag t sign ht (Γ:=Γ)
    (by simp [Γ,reverseBase]) (by simp [Γ,reverseBase]) (hyp (by simp [Γ,reverseBase]))
    hL hG (hyp (by simp [Γ,reverseBase])) hy (hyp (by simp [Γ,reverseBase]))
  apply oracleAtomIntro b.parity eq b.hEq _ oracle t e₃ a sign hG
  cases sign
  · have hz : Derives B truth Γ (tableCell i lt b.rel r₃ l (.num 0)) :=
      useTwo (cellTransport i lt eq b.rel b.relScope b.hEq r₃ l y (.num 0)) hy hd
    have hn:=useTwo (canonicalTaskZero b.parity i lt eq b.rel b.relScope b.hLt b.hEq r₃ a l 0) hL hz
    simp only [Formula.replace,ite_true]
    rw [canonicalOracleAt _ _ _ b.relScope]
    exact hn
  · have hp:=canonicalTaskIntro i lt b.rel b.relScope r₃ a l y 0 hL hy hd
    simp only [Formula.replace,ite_true]
    rw [canonicalOracleAt _ _ _ b.relScope]
    exact hp

#print axioms reverseOracle
end ParameterFreeReaders.Buchholz.ID.ND
