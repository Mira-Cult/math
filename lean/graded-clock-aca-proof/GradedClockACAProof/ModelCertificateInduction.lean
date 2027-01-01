import GradedClockACAProof.ModelValue
import GradedClockACAProof.RelationFullInduction
import GradedClockArithmetic.ClosedOpening.CertificateInduction
import GradedClockArithmetic.ClosedOpening.ModelCertificate

/-! Full arithmetic induction over the literal stored-fold proof table.
The induction predicate is exactly the previously published finite
conjunction of certificate rows, with the first actual universal
test bank as a set parameter. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Aperture.Graded.Port.Numerical.ModelCertificateInduction
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Candidate Aperture.Graded.ArrowFloor.Model
open L2Logic L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open L2Logic.ACA0.ArithmeticHenkin
open CertificateInduction ModelLogical ModelValue
open scoped Aperture.PRA.Packed

theorem checkerRead {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
    (B : Nat → M → Prop) (n d : Nat) (a : Form) (x r t : M) :
    modelHolds B (checker n d a) (args3 t x r) ↔
      FoldModel.certified n d (FoldModel.row a r x) t := by
  simp only [checker,checkPR,modelHolds,twoE,pairE,constE,Equations.proj]
  rfl

theorem claimRead {M : Type} [Aperture.PRA.Ops M] [Aperture.PRA.Model M]
    (B : Nat → M → Prop) (n d H : Nat) (a : Form) (x r t : M) :
    modelHolds B (claim n d H a) (args3 x r t) ↔
      (FoldModel.certified n d (FoldModel.row a r x) t →
        modelHolds B (assigned d H a) (args2 x r)) := by
  rw [claim,modelHolds,mapModel,mapModel]
  have e1 : (fun j=>eval (rotate j) (args3 x r t)) = args3 t x r := by
    funext j
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun v=>Fin.cases ?_ (fun z=>Fin.elim0 z) v) k) j
    all_goals simp only [rotate,Fin.cases_zero,Fin.cases_succ,Equations.proj]; rfl
  have e2 : (fun j=>eval (takePair j) (args3 x r t)) = args2 x r := by
    funext j
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) j
    all_goals simp only [takePair,Fin.cases_zero,Fin.cases_succ,Equations.proj]; rfl
  rw [e1,e2,checkerRead]

variable {Θ : L2.Form → Prop} (Dg : SetDiagram Θ)
local notation "Db" => Dg.toLogicalDiagram
local notation "N" => Number Db
local notation "B" => predicateAssignment Db

def Law (n d H : Nat) (a : Form) (x r : N) : Prop :=
  letI := numberOps Db
  Value B (Rel B (ConeForm.T (boardNextPR n d) H)) n d (fun _=>0) (.closed a) x r

/-- The compulsory numeral body may exceed the height bound after
adding an ordinary binder itself. Read its opening row directly,
using the bound on the body, as in the actual certificate ABI. -/
theorem assignedRead (n d H : Nat) (a : Form) (ok : Fold.bodyOK d a)
    (setup : Dg.Has (layer n d H).setup) (x r : N) :
    letI := numberOps Db
    Rel B (assigned d H a) x r ↔ Law Dg n d H a x r := by
  letI := numberOps Db
  letI := numberModel Db
  let s := Layers.start n d H
  have hbody : a.check 0 (max d 2) 1 :=
    Form.checked.mpr ⟨ok.2.1,Nat.le_of_eq (Form.plainLevel ok.1),ok.2.2⟩
  change Rel B (Layers.value n d (Layers.advance n d 0 s) (fun _=>0) (.closed a)) x r ↔ _
  rw [ModelLayers.rowModel Dg n d 0 s a (inBank ok) setup x r,Law,Value]
  apply forall_congr'
  intro Y
  apply (contGood _ _ _ _ _ _).trans
  apply goodCongr
  · intro y k
    exact ModelLayers.TPayload Dg s Y (args2 y k)
  · intro y
    exact (ModelValue.payload n d s Y a y (S r)).trans
      (valueRead Dg n d H a 0 1 (fun _=>Y) hbody (by simp [Layers.tower]) y (S r))

theorem predicateRead (n d H : Nat) (as : List Form)
    (all : ∀ a ∈ as,Fold.bodyOK d a)
    (setup : Dg.Has (layer n d H).setup) (t : N) :
    letI := numberOps Db
    modelHolds B (predicate n d H as) (fun _=>t) ↔
      ∀ a ∈ as,∀ x r,FoldModel.certified n d (FoldModel.row a r x) t → Law Dg n d H a x r := by
  letI := numberOps Db
  letI := numberModel Db
  induction as with
  | nil =>
    simp [predicate,modelHolds]
  | cons a as ih =>
    have ok : Fold.bodyOK d a := all _ (.head _)
    have tail : modelHolds B (predicate n d H as) (fun _=>t) ↔
      ∀ a ∈ as,∀ x r,FoldModel.certified n d (FoldModel.row a r x) t → Law Dg n d H a x r :=
      ih (fun a h=>all a (.tail _ h))
    rw [predicate,modelAnd,tail]
    have read : modelHolds B (.all (.all (claim n d H a))) (fun _=>t) ↔
        ∀ x r,FoldModel.certified n d (FoldModel.row a r x) t → Law Dg n d H a x r := by
      simp only [modelHolds]
      constructor
      · intro h x r e
        have arg : Fin.cases x (Fin.cases r (fun _ : Fin 1=>t)) = args3 x r t := by
          funext j
          exact Fin.cases rfl (fun k=>Fin.cases rfl (fun v=>Fin.cases rfl (fun z=>Fin.elim0 z) v) k) j
        have hx := h r x
        rw [arg] at hx
        exact (assignedRead Dg n d H a ok setup x r).mp ((claimRead B n d H a x r t).mp hx e)
      · intro h r x
        have arg : Fin.cases x (Fin.cases r (fun _ : Fin 1=>t)) = args3 x r t := by
          funext j
          exact Fin.cases rfl (fun k=>Fin.cases rfl (fun v=>Fin.cases rfl (fun z=>Fin.elim0 z) v) k) j
        rw [arg,claimRead]
        intro e
        exact (assignedRead Dg n d H a ok setup x r).mpr (h x r e)
    rw [read]
    constructor
    · rintro ⟨h,k⟩ b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact h
      · exact k _ hb
    · intro h
      exact ⟨h a (.head _),fun b hb=>h b (.tail _ hb)⟩

/-- Every accepted table, including those of nonstandard size, has
the advertised opening law provided that each checked local rule
preserves the law from strictly smaller accepted table codes. -/
theorem certificateInduction (n d H : Nat) (setup : Dg.Has (layer n d H).setup)
    (step : letI := numberOps Db
      ∀ t : N,(∀ u,u<ₚt→∀ a,Fold.bodyOK d a→∀ x r,
        FoldModel.certified n d (FoldModel.row a r x) u → Law Dg n d H a x r) →
      ∀ a,Fold.bodyOK d a→∀ x r,
        FoldModel.certified n d (FoldModel.row a r x) t → Law Dg n d H a x r) :
    letI := numberOps Db
    ∀ t : N,∀ a,Fold.bodyOK d a→∀ x r,
      FoldModel.certified n d (FoldModel.row a r x) t → Law Dg n d H a x r := by
  letI := numberOps Db
  letI := numberModel Db
  have I : FullInduction B := fullInduction Db (ZValue Db).symm (fun t=>(succValue Db t).symm)
  apply I.strongOn (predicate n d H (rows d)) Fin.elim0
    (p:=fun t=>∀ a,Fold.bodyOK d a→∀ x r,
      FoldModel.certified n d (FoldModel.row a r x) t → Law Dg n d H a x r)
  · intro t
    have e : Fin.cases t Fin.elim0 = (fun _ : Fin 1=>t) := by
      funext j; exact Fin.cases rfl (fun j=>Fin.elim0 j) j
    rw [e,predicateRead Dg n d H _ (fun _ h=>inRows.mp h) setup t]
    simp only [inRows]
  · exact step

#print axioms assignedRead
#print axioms certificateInduction
end Aperture.Graded.Port.Numerical.ModelCertificateInduction
