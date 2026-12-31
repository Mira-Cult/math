import ParameterFreeReadersCoding.OracleReverseAll
import ParameterFreeReadersCoding.OracleCellSpec
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge Aperture.Code
open PRSource (GraphParity graphAtom graphRename)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (Guard graphGuard withGraph useSequent envConsPR)
open Candidates.ND (Derives hyp)
variable {B : Bank} {truth : Nat→List Nat→Bool} {i j lt eq oracle : Nat} {F : Formula}

theorem predGuard (parity : GraphParity truth) (x a : NTerm) (env : Nat→Nat) :
    (graphGuard pred [x] a).holds truth env ↔ a.eval env=unary pred (x.eval env) :=
  parity pred _ _ rfl

def selectedNumeral (parity : GraphParity truth) (lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (x a : NTerm) : StandardProof B truth [.arith eq [x,a.succ] true,(active lt x).neg,(graphAtom pred [x] a).neg] := by
  apply guardedArithmetic [⟨lt,[.num 0,x],true⟩,graphGuard pred [x] a] ⟨eq,[x,a.succ],true⟩
  intro env h
  have hx:=(hLt _ _).mp (h ⟨lt,[.num 0,x],true⟩ List.mem_cons_self)
  have ha:=(predGuard parity x a env).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [runPred] at ha
  apply (hEq _ _).mpr
  change x.eval env=a.succ.eval env
  rw [NTerm.succ,NTerm.eval_add,ha]
  omega

noncomputable def reverseEx (b : OracleReverseBank B truth i j lt eq oracle F) (tag : Nat) (C : Formula)
    (ht : (tag,.ex C)∈oracleTasks 1 F) (d : ReverseValid b (tag+1) C) : ReverseValid b tag (.ex C) := by
  intro r e k x
  apply withGraph b.parity pred [x] rfl
  rw [reverseEvalShift,reverseBaseRename]
  let r₁:=r.rename Nat.succ; let e₁:=e.rename Nat.succ; let k₁:=k.rename Nat.succ; let x₁:=x.rename Nat.succ
  let Γ₁:=graphAtom pred [x₁] (.var 0)::reverseBase b r₁ e₁ k₁ x₁ tag
  change Derives B truth Γ₁ (envEvalOracle (.ex C) oracle (canonicalOracle i lt b.rel r₁) e₁)
  apply withGraph b.parity envConsPR [.var 0,e₁] rfl
  rw [reverseEvalShift]
  simp only [Γ₁,List.map_cons,graphRename,reverseBaseRename]
  let r₂:=r₁.rename Nat.succ; let e₂:=e₁.rename Nat.succ; let k₂:=k₁.rename Nat.succ; let x₂:=x₁.rename Nat.succ
  let Γ₂:=graphAtom envConsPR [.var 1,e₂] (.var 0)::graphAtom pred [x₂] (.var 1)::reverseBase b r₂ e₂ k₂ x₂ tag
  change Derives B truth Γ₂ (envEvalOracle (.ex C) oracle (canonicalOracle i lt b.rel r₂) e₂)
  apply b.withEntry r₂ (.var 0) (tag+1) (by simp [Γ₂,reverseBase])
  rw [reverseEvalShift,reverseEvalShift]
  simp only [Γ₂,List.map_cons,graphRename,reverseBaseRename]
  let r₄:=shiftT2 r₂; let e₄:=shiftT2 e₂; let k₄:=shiftT2 k₂; let x₄:=shiftT2 x₂
  let a : NTerm:=.var 3; let e' : NTerm:=.var 2; let l : NTerm:=.var 1; let y : NTerm:=.var 0
  let Γ:=tableCell i lt b.rel r₄ l y::keyGraph (tag+1) e' l::graphAtom envConsPR [a,e₄] e'::
    graphAtom pred [x₄] a::reverseBase b r₄ e₄ k₄ x₄ tag
  change Derives B truth Γ (envEvalOracle (.ex C) oracle (canonicalOracle i lt b.rel r₄) e₄)
  have he : Derives B truth Γ (.arith eq [x₄,a.succ] true) :=
    useTwo (selectedNumeral b.parity lt eq b.hLt b.hEq x₄ a) (hyp (by simp [Γ,reverseBase])) (hyp (by simp [Γ,reverseBase]))
  have hG : Derives B truth Γ (graphAtom envConsPR [a,e₄] e'):=hyp (by simp [Γ,reverseBase])
  have ha:=b.exChild r₄ e₄ k₄ x₄ a e' l y tag C ht (Γ:=Γ)
    (by simp [Γ,reverseBase]) (by simp [Γ,reverseBase])
    (hyp (by simp [Γ,reverseBase])) (hyp (by simp [Γ,reverseBase])) hG
    (hyp (by simp [Γ,reverseBase])) (hyp List.mem_cons_self) he
  have hC:=reverseUse b (tag+1) C d r₄ e' l y (Γ:=Γ) (by simp [Γ,reverseBase]) (by simp [Γ,reverseBase])
    (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (hyp List.mem_cons_self) ha
  let W:=canonicalOracle i lt b.rel r₄
  have hS:=taskExIntro eq oracle W C e₄ x₄ a e' Γ he hG hC
  exact useSequent [taskActiveSpec eq oracle W (.ex C) e₄ x₄] (taskActiveTruth eq oracle W (.ex C) e₄ x₄)
    (fun q h=>by have he:=List.mem_singleton.mp h; subst q; exact hS)

#print axioms reverseEx
end ParameterFreeReaders.Buchholz.ID.ND
