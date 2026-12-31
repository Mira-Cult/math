import ParameterFreeReadersCoding.OracleTaskBranches
import ParameterFreeReadersCoding.EnvEvalAtomReadback
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom GraphParity)
open Candidates (useSequent envConsPR)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight orLeft orRight orElim contradiction weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool} {Γ : Sequent}

def taskTruth (lt eq oracle : Nat) (W F : Formula) (e z : NTerm)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hS : Derives B truth Γ (taskSpec eq oracle W F e z))
    (hA : Derives B truth Γ (active lt z)) :
    Derives B truth Γ (envEvalOracle F oracle W e) :=
  useSequent [taskSpec eq oracle W F e z,active lt z] (taskTruthFromActive lt eq oracle W F e z hLt hEq)
    (fun q h=>by
      by_cases he:q=taskSpec eq oracle W F e z
      · subst q; exact hS
      · have he':q=active lt z := by simpa [he] using h
        subst q; exact hA)

def taskActivity (lt eq oracle : Nat) (W F : Formula) (e z : NTerm)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hS : Derives B truth Γ (taskSpec eq oracle W F e z))
    (hA : Derives B truth Γ (envEvalOracle F oracle W e)) :
    Derives B truth Γ (active lt z) :=
  useSequent [taskSpec eq oracle W F e z,envEvalOracle F oracle W e] (taskActiveFromTruth lt eq oracle W F e z hLt hEq)
    (fun q h=>by
      by_cases he:q=taskSpec eq oracle W F e z
      · subst q; exact hS
      · have he':q=envEvalOracle F oracle W e := by simpa [he] using h
        subst q; exact hA)

def taskConjLeft (lt eq oracle : Nat) (W A C : Formula) (e x y : NTerm)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hS : Derives B truth Γ (taskSpec eq oracle W (.conj A C) e x))
    (hA : Derives B truth Γ (active lt x))
    (hC : Derives B truth Γ (taskSpec eq oracle W A e y)) :
    Derives B truth Γ (active lt y) :=
  taskActivity lt eq oracle W A e y hLt hEq hC (andLeft (taskTruth lt eq oracle W (.conj A C) e x hLt hEq hS hA))

def taskConjRight (lt eq oracle : Nat) (W A C : Formula) (e x y : NTerm)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hS : Derives B truth Γ (taskSpec eq oracle W (.conj A C) e x))
    (hA : Derives B truth Γ (active lt x))
    (hC : Derives B truth Γ (taskSpec eq oracle W C e y)) :
    Derives B truth Γ (active lt y) :=
  taskActivity lt eq oracle W C e y hLt hEq hC (andRight (taskTruth lt eq oracle W (.conj A C) e x hLt hEq hS hA))

def taskAllChild (lt eq oracle : Nat) (W C : Formula) (e a e' x y : NTerm)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hS : Derives B truth Γ (taskSpec eq oracle W (.all C) e x))
    (hA : Derives B truth Γ (active lt x))
    (hG : Derives B truth Γ (graphAtom envConsPR [a,e] e'))
    (hC : Derives B truth Γ (taskSpec eq oracle W C e' y)) :
    Derives B truth Γ (active lt y) :=
  taskActivity lt eq oracle W C e' y hLt hEq hC
    (oracleAllRead C W oracle e a e' (taskTruth lt eq oracle W (.all C) e x hLt hEq hS hA) hG)

def taskOracleLiteral (parity : GraphParity truth) (lt eq oracle : Nat) (W : Formula) (t e a x y : NTerm) (b : Bool)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hS : Derives B truth Γ (taskSpec eq oracle W (.row oracle t b) e x))
    (hA : Derives B truth Γ (active lt x))
    (hG : Derives B truth Γ (graphAtom (envTermPR t) [e] a))
    (hC : Derives B truth Γ (bitSpec eq W a y)) :
    Derives B truth Γ (if b then active lt y else .arith eq [y,.num 0] true) := by
  have d:=oracleAtomRead parity eq hEq W oracle t e a b hG (taskTruth lt eq oracle W (.row oracle t b) e x hLt hEq hS hA)
  cases b
  · change Derives B truth Γ (.arith eq [y,.num 0] true)
    have hd : Derives B truth Γ (W.at a).neg := by simpa [Formula.replace] using d
    apply useSequent [bitSpec eq W a y,(W.at a).neg] (bitZeroFromNeg eq W a y)
    intro q h
    by_cases he:q=bitSpec eq W a y
    · subst q; exact hC
    · have he':q=(W.at a).neg := by simpa [he] using h
      subst q; exact hd
  · change Derives B truth Γ (active lt y)
    have hd : Derives B truth Γ (W.at a) := by simpa [Formula.replace] using d
    apply useSequent [bitSpec eq W a y,W.at a] (bitActiveFromTruth lt eq W a y hLt hEq)
    intro q h
    by_cases he:q=bitSpec eq W a y
    · subst q; exact hC
    · have he':q=W.at a := by simpa [he] using h
      subst q; exact hd

#print axioms taskOracleLiteral
#print axioms taskAllChild
end ParameterFreeReaders.Buchholz.ID.ND
