import ParameterFreeReadersCoding.EnvEvalReadback
set_option autoImplicit false
set_option maxRecDepth 1024
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphBody graphAt graphRename graphFunctional)
open Candidates (useSequent)
open Candidates.ND (Derives hyp weaken andIntro andLeft andRight existsIntro existsElim negIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def oracleAtomBody (W : Formula) (j : Nat) (t e : NTerm) : Formula :=
  .conj (graphBody (envTermPR t) [e]) ((Formula.row j (.var 0) true).replace j W.shiftParams)

theorem oracleAtomPos (W : Formula) (j : Nat) (t e : NTerm) :
    envEvalOracle (.row j t true) j W e=.ex (oracleAtomBody W j t e) := rfl

theorem oracleAtomBodyAt (W : Formula) (j : Nat) (t e a : NTerm) :
    (oracleAtomBody W j t e).at a =
      .conj (graphAtom (envTermPR t) [e] a) ((Formula.row j a true).replace j W) := by
  unfold oracleAtomBody
  change Formula.conj ((graphBody (envTermPR t) [e]).at a)
    (((Formula.row j (.var 0) true).replace j W.shiftParams).at a)=_
  rw [graphAt,replaceAtEnv]
  rfl

def oracleAtomPosIntro (W : Formula) (j : Nat) (t e a : NTerm) {Γ : Sequent}
    (hg : Derives B truth Γ (graphAtom (envTermPR t) [e] a))
    (hd : Derives B truth Γ ((Formula.row j a true).replace j W)) :
    Derives B truth Γ (envEvalOracle (.row j t true) j W e) := by
  rw [oracleAtomPos]
  apply existsIntro a
  rw [oracleAtomBodyAt]
  exact andIntro hg hd

private def oracleAtomPosReadBase (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W : Formula) (j : Nat) (t e a : NTerm) :
    Derives B truth [graphAtom (envTermPR t) [e] a,envEvalOracle (.row j t true) j W e]
      ((Formula.row j a true).replace j W) := by
  let Γ := [graphAtom (envTermPR t) [e] a,envEvalOracle (.row j t true) j W e]
  have hd : Derives B truth Γ (envEvalOracle (.row j t true) j W e):=hyp (by simp [Γ])
  change Derives B truth Γ _
  rw [oracleAtomPos] at hd
  apply existsElim hd
  let Δ:=oracleAtomBody W j t e::Γ.map (Formula.rename Nat.succ)
  let e':=e.rename Nat.succ
  let a':=a.rename Nat.succ
  have hh : Derives B truth Δ (oracleAtomBody W j t e):=hyp List.mem_cons_self
  have h₁ : Derives B truth Δ (graphAtom (envTermPR t) [e'] (.var 0)):=andLeft hh
  have h₂ : Derives B truth Δ ((Formula.row j (.var 0) true).replace j W.shiftParams):=andRight hh
  have h₃ : Derives B truth Δ (graphAtom (envTermPR t) [e'] a') := by
    apply hyp
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨graphAtom (envTermPR t) [e] a,List.mem_cons_self,?_⟩
    rw [graphRename]
    rfl
  have he : Derives B truth Δ (.arith eq [.var 0,a'] true) := by
    apply useSequent [graphAtom (envTermPR t) [e'] (.var 0),graphAtom (envTermPR t) [e'] a']
      (graphFunctional parity eq hEq (envTermPR t) [e'] rfl (.var 0) a')
    intro q hq
    by_cases h : q=graphAtom (envTermPR t) [e'] (.var 0)
    · subst q; exact h₁
    · have h':=List.mem_singleton.mp ((List.mem_cons.mp hq).resolve_left h)
      subst q; exact h₃
  rw [replaceRenameEnv]
  exact envLiteralTransportReplace eq hEq (.row j) true j W.shiftParams [] [] (.var 0) a' h₂ he

def oracleAtomPosRead (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W : Formula) (j : Nat) (t e a : NTerm) {Γ : Sequent}
    (hg : Derives B truth Γ (graphAtom (envTermPR t) [e] a))
    (hd : Derives B truth Γ (envEvalOracle (.row j t true) j W e)) :
    Derives B truth Γ ((Formula.row j a true).replace j W) := by
  apply useSequent [graphAtom (envTermPR t) [e] a,envEvalOracle (.row j t true) j W e]
    (oracleAtomPosReadBase parity eq hEq W j t e a)
  intro q h
  by_cases he : q=graphAtom (envTermPR t) [e] a
  · subst q; exact hg
  · have h':=List.mem_singleton.mp ((List.mem_cons.mp h).resolve_left he)
    subst q; exact hd

theorem oracleAtomNeg (W : Formula) (j : Nat) (t e : NTerm) :
    (envEvalOracle (.row j t true) j W e).neg=envEvalOracle (.row j t false) j W e := by
  unfold envEvalOracle
  rw [←replaceNegEnv,envEvalNeg]
  rfl

def oracleAtomRead (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W : Formula) (j : Nat) (t e a : NTerm) (b : Bool) {Γ : Sequent}
    (hg : Derives B truth Γ (graphAtom (envTermPR t) [e] a))
    (hd : Derives B truth Γ (envEvalOracle (.row j t b) j W e)) :
    Derives B truth Γ ((Formula.row j a b).replace j W) := by
  cases b with
  | true=>exact oracleAtomPosRead parity eq hEq W j t e a hg hd
  | false =>
    rw [←oracleAtomNeg] at hd
    change Derives B truth Γ ((Formula.row j a true).neg.replace j W)
    rw [replaceNegEnv]
    apply negIntro (q:=envEvalOracle (.row j t true) j W e)
    · apply oracleAtomPosIntro W j t e a (weaken (by intro q h; exact List.mem_cons_of_mem _ h) hg)
      exact hyp List.mem_cons_self
    · exact weaken (by intro q h; exact List.mem_cons_of_mem _ h) hd

def oracleAtomIntro (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W : Formula) (j : Nat) (t e a : NTerm) (b : Bool) {Γ : Sequent}
    (hg : Derives B truth Γ (graphAtom (envTermPR t) [e] a))
    (hd : Derives B truth Γ ((Formula.row j a b).replace j W)) :
    Derives B truth Γ (envEvalOracle (.row j t b) j W e) := by
  cases b with
  | true=>exact oracleAtomPosIntro W j t e a hg hd
  | false =>
    change Derives B truth Γ ((Formula.row j a true).neg.replace j W) at hd
    rw [replaceNegEnv] at hd
    rw [←oracleAtomNeg]
    apply negIntro (q:=(Formula.row j a true).replace j W)
    · exact oracleAtomPosRead parity eq hEq W j t e a
        (weaken (by intro q h; exact List.mem_cons_of_mem _ h) hg) (hyp List.mem_cons_self)
    · exact weaken (by intro q h; exact List.mem_cons_of_mem _ h) hd

#print axioms oracleAtomRead
#print axioms oracleAtomIntro
end ParameterFreeReaders.Buchholz.ID.ND
