import OriginalSeedRecoder.Transport.PrinterSize

/-! Traversal geometry for higher-order syntax operations. Unlike Kit,
    a second inherited argument may depend on the first computed result.
    Child *syntax* and the number of recursive calls remain determined by
    the syntax field alone. Hence we can count stack steps without
    special-casing the transport environment. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

structure Profile where
  arity : E
  left : E
  right : E

namespace Profile
variable (p : Profile)

def mode (x : M) := at1 p.arity x
def L (x : M) := at1 p.left x
def R (x : M) := at1 p.right x
def weight (x : M) := cond (p.mode x) Z x

/-- In the one-child case the auxiliary right child code is zero.
    The value computed by it is never inspected. -/
def Safe (M : Type) [Ops M] :=
  ∀ x : M, p.mode x ≠ Z → S (p.L x ⊕ₚ p.R x) ≤ₚ x

def counts : Fold where
  rank := chooseZero p.arity .zero arg
  base := .zero
  left := p.left
  right := p.right
  combine :=
    let s := inc (inc (Code.left (Code.right arg)))
    let t := inc (inc (Code.right (Code.right arg)))
    eqIf (via p.arity (Code.left arg)) (constant 1) s (add s t)

def time (x : M) := at1 p.counts.term x

theorem weightEq (x : M) : p.counts.weight x = p.weight x := by
  change at1 (chooseZero p.arity .zero arg) x = _
  unfold at1
  rw [chooseE,Equations.zero,argN,arg0];rfl

theorem smaller (x : M) : p.weight x ≤ₚ x := by
  rw [weight]
  by_cases a : p.mode x = Z
  · rw [a,condZ];exact leZ _
  · rw [condNZ a];exact leR _

theorem dropsAt (ok : p.Safe M) {x : M} (h : p.mode x ≠ Z) :
    p.L x <ₚ x ∧ p.R x <ₚ x :=
  ⟨leTrans (leSucc (leParts _ _)) (ok x h),leTrans (leSucc (leParts' _ _)) (ok x h)⟩

theorem good (ok : p.Safe M) : p.counts.Good M := by
  intro x h
  rw [weightEq,weight] at h
  have t : p.mode x ≠ Z := by intro e;rw [e,condZ] at h;exact h rfl
  rw [p.weightEq x,weight,condNZ t,p.weightEq,p.weightEq]
  obtain ⟨l,r⟩ := p.dropsAt ok t
  exact ⟨leTrans (leSucc (p.smaller _)) l,leTrans (leSucc (p.smaller _)) r⟩

theorem terminal {x : M} (e : p.mode x = Z) : p.time x = Z := by
  rw [time,Fold.leaf]
  · exact Equations.zero _
  · rw [weightEq,weight,e,condZ]

theorem active (ok : p.Safe M) {x : M} (e : p.mode x ≠ Z) :
    p.time x =
      Exec.eqv (p.mode x) O (S (S (p.time (p.L x))))
        (S (S (p.time (p.L x))) ⊕ₚ S (S (p.time (p.R x)))) := by
  have h : p.counts.weight x ≠ Z := by
    rw [weightEq,weight,condNZ e]
    intro v
    have i := ok x e;rw [v] at i;exact noSuccZ _ i
  rw [time,Fold.node _ (p.good ok) h]
  unfold Binary.merge
  change eval _ (push _ Fin.elim0) = _
  simp only [counts,Exec.eqvE,pra_eval]
  unfold time
  rfl

theorem oneChild (ok : p.Safe M) {x : M} (e : p.mode x = O) :
    p.time x = S (S (p.time (p.L x))) := by
  rw [p.active ok (show p.mode x ≠ Z by rw [e];exact Equations.nz _),Exec.eqvHit _ _ e]

theorem twoChildren (ok : p.Safe M) {x : M} (e : p.mode x ≠ Z) (f : p.mode x ≠ O) :
    p.time x = S (S (p.time (p.L x))) ⊕ₚ S (S (p.time (p.R x))) := by
  rw [p.active ok e,Exec.eqvMiss _ _ f]

#print axioms active
end Profile
end Aperture.PRA.Finite.Printer