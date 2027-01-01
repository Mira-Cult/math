import GradedClockACAProof.ArithSetReadback
import GradedClockArithmetic.ClosedOpening.ModelLogical
import ArithmeticHenkin.FreshRepresentative

/-! Exact model reading of each finite comprehension bank, including
arbitrary numerical box and age pairs and every available payload
predicate. No standard enumeration of replies is used. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.ModelLayers
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.ACA0.Context L2Logic.ACA0.ArithmeticHenkin
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation
open Layers

theorem modelAgree {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
    (B C : Nat → M → Prop) {k : Nat} (r : Relation k) (xs : Fin k → M)
    (h : ∀ X ∈ r.setNames,∀ x,B X x ↔ C X x) :
    modelHolds B r xs ↔ modelHolds C r xs := by
  induction r with
  | check p => rfl
  | mem X p => exact h X (by simp [Relation.setNames]) _
  | imp p q ih jh =>
    exact imp_congr (ih xs (fun X e=>h X (List.mem_append_left _ e)))
      (jh xs (fun X e=>h X (List.mem_append_right _ e)))
  | neg p ih => exact not_congr (ih xs h)
  | all p ih => exact forall_congr' fun a=>ih (Fin.cases a xs) h

theorem allSetCongr {Θ : L2.Form → Prop} {p q : L2.Form} (X : Nat)
    (h : ∀ Γ,D Θ Γ p ↔ D Θ Γ q) :
    ∀ Γ,D Θ Γ (.all1 X p) ↔ D Θ Γ (.all1 X q) := by
  have rule : D Θ [] (.imp (.all1 X p) (.all1 X q)) := by
    apply introImp
    apply gen1 (X:=X) ((h [.all1 X p]).mp (all1Self (X:=X) (hyp (by simp))))
    simp [L2.Form.freeSetVars]
  have back : D Θ [] (.imp (.all1 X q) (.all1 X p)) := by
    apply introImp
    apply gen1 (X:=X) ((h [.all1 X q]).mpr (all1Self (X:=X) (hyp (by simp))))
    simp [L2.Form.freeSetVars]
  intro Γ
  exact ⟨mp (weaken rule (by simp)),mp (weaken back (by simp))⟩

variable (Dg : SetDiagram Pi11CA0.Extra)
local notation "Dbase" => Dg.toLogicalDiagram
local notation "N" => Number Dbase
local notation "B" => predicateAssignment Dbase

/-- T depends only on the inherited table name, not the newly bound
payload variable. -/
theorem TPayload (s : Stage) (Y : Nat) (xs : Fin 2 → N) :
    letI := numberOps Dbase
    modelHolds (fun Z=> B (if Z=s.I+1 then Y else Z)) s.T xs ↔ modelHolds B s.T xs := by
  letI := numberOps Dbase
  letI := numberModel Dbase
  apply modelAgree
  intro X e x
  have e := s.onlyInput X e
  subst X
  simp

/-- Exact model predicate for the opening row at the actual pair of
model values. In the right hand side the bound set name is replaced
by each available name, with the input bank left unchanged. -/
theorem rowModel (n d i : Nat) (s : Stage) (a : Form) (h : a ∈ bodies d i)
    (setup : Dg.Has (bank n d i s).setup) (f r : N) :
    letI := numberOps Dbase
    ModelLogical.Rel B (value n d (advance n d i s) (fun _=>0) (.closed a)) f r ↔
      ∀ Y, ModelLogical.Continue (fun Z=>B (if Z=s.I+1 then Y else Z))
        s.T (value n d s (fun _=>s.I+1) a) (lit (Graded.Code.instr .opening)) f (S r) := by
  letI := numberOps Dbase
  letI := numberModel Dbase
  let p := test n d s a
  let avoid := 1 :: boundNums p
  obtain ⟨y,hy,eq⟩ := freshRepresentative Dbase (pairN f r) avoid
  have ne : 1 ≠ y := Ne.symm (fun e=>hy (by simp [avoid,e]))
  have safe : L2.SafeSubst0 1 (.var y) p := safeVarOfNoBind _ _ _ (fun e=>hy (by simp [avoid,e]))
  let ts : Fin 2 → Term := args2 (representative Dbase f) (representative Dbase r)
  have te : (fun i=>mkNumber Dbase (ts i)) = args2 f r := by
    funext i
    exact Fin.cases (representativeExact Dbase f) (fun j=>Fin.cases
      (representativeExact Dbase r) (fun k=>Fin.elim0 k) j) i
  have pairVal : eval (pair (.proj 0) (.proj 1)) (fun i=>mkNumber Dbase (ts i)) =
      mkNumber Dbase (.var y) := by
    rw [te,pairE,Equations.proj,Equations.proj,eq]
    rfl
  have pg : Dg.Has (graph (pair (.proj 0) (.proj 1)) ts (.var y)) :=
    (evalGraphHas Dbase _ _ _).mp pairVal
  have adr : Dg.Has (graph (lookup (bodies d i) a) ts
      ((bank n d i s).address ((bodies d i).idxOf a + 1) (.var y))) := by
    rw [lookup_address n d i s a]
    apply Dg.toLogicalDiagram.apply (address_graph _ _ (Γ:=[graph (pair (.proj 0) (.proj 1)) ts (.var y)])
      (hyp (by simp)))
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact pg
  have row := Dg.toLogicalDiagram.apply
    ((bank n d i s).row (Γ:=[(bank n d i s).setup]) (hyp (by simp))
      (row_index n s h) ne safe) (by intro q hq; rw [List.mem_singleton.mp hq]; exact setup)
  have e := Dg.toLogicalDiagram.and.mp row
  have iffRow : Dg.Has (.mem ((bank n d i s).address ((bodies d i).idxOf a + 1) (.var y)) (s.I+2)) ↔
      Dg.Has (.all1 (s.I+1) (p.subst0 1 (.var y))) :=
    ⟨Dg.toLogicalDiagram.mp e.1,Dg.toLogicalDiagram.mp e.2⟩
  let R := Logical.opening s.T (value n d s (fun _=>s.I+1) a)
  have sub : ∀ Γ,D Pi11CA0.Extra Γ (p.subst0 1 (.var y)) ↔
      D Pi11CA0.Extra Γ (R.compile (fun _=>.var y)) := by
    intro Γ
    have u := compileSubstDerives (T:=Pi11CA0.Extra) (Γ:=Γ) R
      (fun _=>.var 1) 1 (.var y) safe
    change D Pi11CA0.Extra Γ ((R.compile (fun _=>.var 1)).subst0 1 (.var y)) ↔ _
    simpa only [Term.subst,ite_true] using u
  have allSub := Dg.toLogicalDiagram.iffDerivation (allSetCongr (s.I+1) sub)
  have read := allSetRelation Dg R (fun _=>.var y) (s.I+1)
  have read' : Dg.Has (.all1 (s.I+1) (p.subst0 1 (.var y))) ↔
      ∀ Y, ModelLogical.Continue (fun Z=>B (if Z=s.I+1 then Y else Z))
        s.T (value n d s (fun _=>s.I+1) a) (lit (Graded.Code.instr .opening)) f (S r) := by
    rw [allSub,read]
    apply forall_congr'
    intro Y
    change modelHolds _ (Logical.opening s.T (value n d s (fun _=>s.I+1) a))
      (fun _=>mkNumber Dbase (.var y)) ↔ _
    rw [eq]
    exact ModelLogical.opening _ _ _ _ _
  have truth := relationTruth Dbase (ZValue Dbase).symm (fun t=>(succValue Dbase t).symm)
    (Relation.mem (s.I+2) (lookup (bodies d i) a)) ts
  rw [te] at truth
  change modelHolds B (.mem (s.I+2) (lookup (bodies d i) a)) (args2 f r) ↔ _
  exact truth.symm.trans ((hasMemGraph Dbase _ _ _ _ adr).trans (iffRow.trans read'))

#print axioms rowModel
end Aperture.Graded.Port.Numerical.ModelLayers
