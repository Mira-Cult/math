import ParameterFreeReadersCoding.OracleTaskTotal
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom)
open Candidates (useSequent em impliesTrans mapEx dropLeftConj)
open Candidates.ND (Derives hyp andIntro andLeft andRight orLeft orRight orElim contradiction existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def taskActiveTruth (eq oracle : Nat) (W : Formula) (F : Formula) (e z : NTerm) :
    Derives B truth [taskActiveSpec eq oracle W F e z] (envEvalOracle F oracle W e) := by
  cases F with
  | arith | row | conj | all=>exact andRight (hyp List.mem_cons_self)
  | disj A C=>
    rw [envOracleDisj]
    unfold taskActiveSpec
    apply orElim (hyp List.mem_cons_self)
    · exact orLeft (andRight (hyp List.mem_cons_self))
    · exact orRight (andRight (hyp List.mem_cons_self))
  | ex C=>
    rw [envOracleEx]
    unfold taskActiveSpec
    exact mapEx _ _ (mapEx _ _ (dropLeftConj _ _))

def taskActivePos (lt eq oracle : Nat) (W : Formula) (F : Formula) (e z : NTerm)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) :
    Derives B truth [taskActiveSpec eq oracle W F e z] (active lt z) := by
  cases F with
  | arith | row | conj | all=>
    apply useSequent [.arith eq [z,.num 1] true] (activeFromEqNum lt eq hLt hEq z (.num 0))
    intro p hp; have he:=List.mem_singleton.mp hp; subst p
    exact andLeft (hyp List.mem_cons_self)
  | disj A C=>
    unfold taskActiveSpec
    apply orElim (hyp List.mem_cons_self)
    · apply useSequent [.arith eq [z,.num 1] true] (activeFromEqNum lt eq hLt hEq z (.num 0))
      intro p hp; have he:=List.mem_singleton.mp hp; subst p
      exact andLeft (hyp List.mem_cons_self)
    · apply useSequent [.arith eq [z,.num 2] true] (activeFromEqNum lt eq hLt hEq z (.num 1))
      intro p hp; have he:=List.mem_singleton.mp hp; subst p
      exact andLeft (hyp List.mem_cons_self)
  | ex C=>
    let P:=taskActiveSpec eq oracle W (.ex C) e z
    let Γ:=[P]
    apply existsElim (hyp List.mem_cons_self : Derives B truth Γ P)
    let Δ₁:=taskExInner eq oracle W.shiftParams C (e.rename Nat.succ) (z.rename Nat.succ) (.var 0)::Γ.map (Formula.rename Nat.succ)
    change Derives B truth Δ₁ (active lt (z.rename Nat.succ))
    apply existsElim (hyp List.mem_cons_self : Derives B truth Δ₁ (taskExInner eq oracle W.shiftParams C (e.rename Nat.succ) (z.rename Nat.succ) (.var 0)))
    let z':=shiftT2 z
    let e':=shiftT2 e
    let F:=Formula.conj (.arith eq [z',(.var 1 : NTerm).succ] true)
      (.conj (graphAtom Candidates.envConsPR [.var 1,e'] (.var 0))
        (envEvalOracle C oracle W.shiftParams.shiftParams (.var 0)))
    let Δ₂:=F::Δ₁.map (Formula.rename Nat.succ)
    change Derives B truth Δ₂ (active lt z')
    apply useSequent [.arith eq [z',(.var 1 : NTerm).succ] true] (activeFromEqNum lt eq hLt hEq z' (.var 1))
    intro p hp; have he:=List.mem_singleton.mp hp; subst p
    exact andLeft (hyp List.mem_cons_self)

def taskTruthFromActive (lt eq oracle : Nat) (W : Formula) (F : Formula) (e z : NTerm)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) :
    Derives B truth [taskSpec eq oracle W F e z,active lt z] (envEvalOracle F oracle W e) := by
  unfold taskSpec
  apply orElim (hyp List.mem_cons_self)
  · have hn := activeNotZero (B:=B) lt eq hLt hEq z
    have hh := andLeft (hyp List.mem_cons_self : Derives B truth
      (.conj (.arith eq [z,.num 0] true) (envEvalOracle F oracle W e).neg::taskSpec eq oracle W F e z::[active lt z])
      (.conj (.arith eq [z,.num 0] true) (envEvalOracle F oracle W e).neg))
    exact contradiction (hyp (by simp)) (useSequent [.arith eq [z,.num 0] true] hn (fun q h=>by
      have e:=List.mem_singleton.mp h; subst q; exact hh))
  · exact Candidates.ND.weaken (by intro q h; have e:=List.mem_singleton.mp h; subst q; exact List.mem_cons_self)
      (taskActiveTruth eq oracle W F e z)

def taskActiveFromTruth (lt eq oracle : Nat) (W : Formula) (F : Formula) (e z : NTerm)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) :
    Derives B truth [taskSpec eq oracle W F e z,envEvalOracle F oracle W e] (active lt z) := by
  unfold taskSpec
  apply orElim (hyp List.mem_cons_self)
  · exact contradiction (hyp (by simp)) (andRight (hyp List.mem_cons_self))
  · exact Candidates.ND.weaken (by intro q h; have e:=List.mem_singleton.mp h; subst q; exact List.mem_cons_self)
      (taskActivePos lt eq oracle W F e z hLt hEq)

def bitTruthFromActive (lt eq : Nat) (W : Formula) (e z : NTerm)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) :
    Derives B truth [bitSpec eq W e z,active lt z] (W.at e) := by
  unfold bitSpec
  apply orElim (hyp List.mem_cons_self)
  · exact contradiction (hyp (by simp))
      (useSequent [.arith eq [z,.num 0] true] (activeNotZero lt eq hLt hEq z) (fun q h=>by
        have e:=List.mem_singleton.mp h; subst q; exact andLeft (hyp List.mem_cons_self)))
  · exact andRight (hyp List.mem_cons_self)

def bitActiveFromTruth (lt eq : Nat) (W : Formula) (e z : NTerm)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) :
    Derives B truth [bitSpec eq W e z,W.at e] (active lt z) := by
  unfold bitSpec
  apply orElim (hyp List.mem_cons_self)
  · exact contradiction (hyp (by simp)) (andRight (hyp List.mem_cons_self))
  · apply useSequent [.arith eq [z,.num 1] true] (activeFromEqNum lt eq hLt hEq z (.num 0))
    intro q hq; have e:=List.mem_singleton.mp hq; subst q
    exact andLeft (hyp List.mem_cons_self)

def bitZeroFromNeg (eq : Nat) (W : Formula) (e z : NTerm) :
    Derives B truth [bitSpec eq W e z,(W.at e).neg] (.arith eq [z,.num 0] true) := by
  unfold bitSpec
  apply orElim (hyp List.mem_cons_self)
  · exact andLeft (hyp List.mem_cons_self)
  · exact contradiction (andRight (hyp List.mem_cons_self)) (hyp (by simp))

#print axioms taskTruthFromActive
#print axioms taskActiveFromTruth
end ParameterFreeReaders.Buchholz.ID.ND
