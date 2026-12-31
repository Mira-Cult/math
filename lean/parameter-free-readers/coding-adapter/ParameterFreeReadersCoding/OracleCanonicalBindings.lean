import ParameterFreeReadersCoding.OracleTaskSyntax
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom GraphParity)
open Candidates (useSequent withGraph)
open Candidates.ND (Derives hyp weaken existsElim andIntro andLeft andRight existsIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def withCell (parity : GraphParity truth) (i j lt eq : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2) (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (r k : NTerm) {Γ : Sequent} {q : Formula} (hr : Derives B truth Γ (.row i r false))
    (body : Derives B truth (tableCell i lt R (r.rename Nat.succ) (k.rename Nat.succ) (.var 0)::
      Γ.map (Formula.rename Nat.succ)) (q.rename Nat.succ)) : Derives B truth Γ q := by
  apply existsElim (useSequent [.row i r false] (relativeCellTotal parity i j lt eq R hR hB hi hN hj hLt hEq r k)
    (fun a ha=>by have h:=List.mem_singleton.mp ha; subst a; exact hr))
  exact body

/-- The canonical interpretation of a task is the existence of a
nonzero value in the definitive cell at its exact decoded address. -/
def canonicalTask (i lt : Nat) (R : Formula) (r : NTerm) (tag : Nat) (e : NTerm) : Formula :=
  .ex (.ex (.conj (keyGraph tag (shiftT2 e) (.var 1))
    (.conj (tableCell i lt R (shiftT2 r) (.var 1) (.var 0)) (active lt (.var 0)))))

theorem canonicalTaskSubst (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r e : NTerm) (tag : Nat) (σ : Nat→NTerm) :
    (canonicalTask i lt R r tag e).subst σ=canonicalTask i lt R (r.subst σ) tag (e.subst σ) := by
  simp only [canonicalTask,Formula.subst,keyGraph,graphSubst,List.map_cons,List.map_nil,shiftT2Lift,
    tableCellSubst _ _ _ hR,active]
  rfl

theorem canonicalTaskRename (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r e : NTerm) (tag : Nat) (ρ : Nat→Nat) :
    (canonicalTask i lt R r tag e).rename ρ=canonicalTask i lt R (r.rename ρ) tag (e.rename ρ) := by
  rw [Formula.rename_as_subst,canonicalTaskSubst _ _ _ hR]; rfl

def canonicalTaskInner (i lt : Nat) (R : Formula) (r : NTerm) (tag : Nat) (e k : NTerm) : Formula :=
  .ex (.conj (keyGraph tag (e.rename Nat.succ) (k.rename Nat.succ))
    (.conj (tableCell i lt R (r.rename Nat.succ) (k.rename Nat.succ) (.var 0)) (active lt (.var 0))))

theorem canonicalTaskAtKey (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r e k : NTerm) (tag : Nat) :
    (Formula.ex (.conj (keyGraph tag (shiftT2 e) (.var 1))
      (.conj (tableCell i lt R (shiftT2 r) (.var 1) (.var 0)) (active lt (.var 0))))).at k=
      canonicalTaskInner i lt R r tag e k := by
  simp only [Formula.at,Formula.subst,keyGraph,graphSubst,List.map_cons,List.map_nil,
    tableCellSubst _ _ _ hR,shiftT2,renameShiftSub,shiftCancel,canonicalTaskInner,active]
  rfl

theorem canonicalTaskAtValue (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r e k z : NTerm) (tag : Nat) :
    (Formula.conj (keyGraph tag (e.rename Nat.succ) (k.rename Nat.succ))
      (.conj (tableCell i lt R (r.rename Nat.succ) (k.rename Nat.succ) (.var 0)) (active lt (.var 0)))).at z=
      .conj (keyGraph tag e k) (.conj (tableCell i lt R r k z) (active lt z)) := by
  simp only [Formula.at,Formula.subst,keyGraph,graphSubst,List.map_cons,List.map_nil,
    tableCellSubst _ _ _ hR,shiftCancel,active]
  rfl

def canonicalTaskIntro (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (r e k z : NTerm) (tag : Nat) {Γ : Sequent}
    (hg : Derives B truth Γ (keyGraph tag e k))
    (hc : Derives B truth Γ (tableCell i lt R r k z)) (ha : Derives B truth Γ (active lt z)) :
    Derives B truth Γ (canonicalTask i lt R r tag e) := by
  unfold canonicalTask
  apply existsIntro k
  rw [canonicalTaskAtKey _ _ _ hR]
  unfold canonicalTaskInner
  apply existsIntro z
  rw [canonicalTaskAtValue _ _ _ hR]
  exact andIntro hg (andIntro hc ha)

#print axioms withCell
#print axioms canonicalTaskIntro
end ParameterFreeReaders.Buchholz.ID.ND
