import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostIterator
import FiniteOrderCollapsing.Structural.GradeZeroProjection
set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped Classical
namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteTrace.LazyNumeric FiniteTrace.GradeZeroProjection
open Aperture.Tier
open Aperture.PRA (Z)
noncomputable section
variable {B : Base}

abbrev Rel (B : Base) := Q B→Prop

/-- System F candidate semantics with impredicative quantification
over actual source-model reals, not over external predicates. The
unused higher-kind clauses are irrelevant by the existing exact
grade-zero certificate projection. -/
def costAlg (B : Base) : Alg (Rel B) where
  base v := v≠Z
  arrow := Arrow
  forallR j P :=
    match j with
    | 0 => fun v=>v≠Z ∧ ∀ A : Nat,Candidate (Mem B A)→P (Mem B A) v
    | _+1 => fun v=>v≠Z
  ap _ F x := F x

theorem costAlgStrict (B : Base) : Strict (costAlg B) := by intro _ _ _; rfl

abbrev CostSem (B : Base) := sem (costAlg B)

def pushReal (α : Dict (Rel B)) (A : Nat) : Dict (Rel B) :=
  push α 0 (show Obj (Rel B) 0 from Mem B A)

theorem pushRealZero (α : Dict (Rel B)) (A : Nat) : pushReal α A 0 0 = Mem B A := by
  exact push0 α 0 (show Obj (Rel B) 0 from Mem B A)

theorem pushRealSucc (α : Dict (Rel B)) (A i : Nat) : pushReal α A 0 (i+1) = α 0 i := by
  exact pushS α 0 (show Obj (Rel B) 0 from Mem B A) i

theorem semCandidate (t : Ty) (ht : typeF t=true) (α : Dict (Rel B))
    (hα : ∀ i,Candidate (α 0 i)) : Candidate (CostSem B t α) := by
  induction t generalizing α with
  | ground =>
    exact ⟨fun _ h=>h,fun h _=>by change Join h≠Z;unfold Join nodeM;exact Aperture.PRA.Equations.nz _⟩
  | var i=>exact hα i
  | app=>contradiction
  | arr a b ia ib =>
    have h : typeF a=true∧typeF b=true:=by simpa [typeF] using ht
    exact arrowCandidate (ib h.2 α hα)
  | all j u ih =>
    cases j with
    | succ j=>contradiction
    | zero=>
      have hu : typeF u=true:=ht
      refine ⟨fun _ h=>h.1,?_⟩
      intro fam hm
      refine ⟨by unfold Join nodeM;exact Aperture.PRA.Equations.nz _,?_⟩
      intro A hA
      have hEnv : ∀ i,Candidate (pushReal α A 0 i) := by
        intro i;cases i with
        | zero=>exact (pushRealZero α A).symm ▸ hA
        | succ i=>exact (pushRealSucc α A i).symm ▸ hα i
      exact (ih hu (pushReal α A) hEnv).2 fam (fun n=>by
        obtain ⟨r,v,hv,hP⟩:=hm n
        exact ⟨r,v,hv,hP.2 A hA⟩)

/-- Source visibility of each fixed finite System F type, under any
actual finite assignment of real parameters. No global satisfaction
for arbitrary type codes occurs. -/
theorem semSeen (t : Ty) (ht : typeF t=true) {Y : Type} {a : Y→Assign.Map}
    (α : Y→Dict (Rel B)) (ρ : Y→Nat→Nat)
    (hα : ∀ y i,α y 0 i=Mem B (ρ y i))
    (hρ : ∀ i,Atom a .real (fun y=>ρ y i))
    (hr : Rich a) {v : Y→Q B} (tv : Term a v) :
    Form B.table a (fun y=>CostSem B t (α y) (v y)) := by
  induction t generalizing Y v with
  | ground=>exact (same tv (Term.fixed hr Z)).neg
  | var i=>
    have h:=memSeen (hρ i) tv
    exact h.iffOf (fun y=>by
      change Mem B (ρ y i) (v y) ↔ α y 0 i (v y)
      rw [hα])
  | app=>contradiction
  | arr A C ia ic =>
    have h : typeF A=true∧typeF C=true:=by simpa [typeF] using ht
    change Form B.table a (fun y=>Arrow (CostSem B A (α y)) (CostSem B C (α y)) (v y))
    apply Form.conj (same tv (Term.fixed hr Z)).neg
    apply allQ
    let tx:=Term.here B a
    apply Form.arr (ia h.1 (fun y=>α y.2) (fun y i=>ρ y.2 i)
      (fun y i=>hα y.2 i) (fun i=>(hρ i).old) (hr.next .nat) tx)
    apply appliesSeen _ (hr.next .nat) tv.old tx
    intro W b j x lift hr' tx'
    exact ic h.2 (fun w=>α (j w).2) (fun w i=>ρ (j w).2 i)
      (fun w i=>hα (j w).2 i) (fun i=>lift (hρ i).old) hr' tx'
  | all k u ih =>
    cases k with
    | succ k=>contradiction
    | zero=>
      have hu : typeF u=true:=ht
      change Form B.table a (fun y=>v y≠Z ∧ ∀ A : Nat,
        Candidate (Mem B A)→CostSem B u (push (α y) 0 (Mem B A)) (v y))
      apply Form.conj (same tv (Term.fixed hr Z)).neg
      apply Form.every (s:=.real) B.enough
      let A:=Atom.fresh .real a
      apply Form.arr (candidateSeen (hr.next .real) A)
      let α' := fun (y : Nat × Y)=>pushReal (α y.2) y.1
      let ρ' := fun (y : Nat × Y) (i : Nat)=>match i with | 0=>y.1 | i+1=>ρ y.2 i
      have hα' : ∀ y i,α' y 0 i=Mem B (ρ' y i) := by
        intro y i
        cases i with
        | zero=>exact pushRealZero (α y.2) y.1
        | succ i=>exact (pushRealSucc (α y.2) y.1 i).trans (hα y.2 i)
      have hρ' : ∀ i,Atom (ext .real a) .real (fun y=>ρ' y i) := by
        intro i;cases i with
        | zero=>exact A
        | succ i=>exact (hρ i).old
      exact ih hu α' ρ' hα' hρ' (hr.next .real) tv.old

theorem semUnaryVisible (t : Ty) (ht : typeF t=true) (α : Dict (Rel B)) (ρ : Nat→Nat)
    (hα : ∀ i,α 0 i=Mem B (ρ i)) : UnaryVisible B (CostSem B t α) := by
  intro Y a x hr tx
  exact semSeen t ht (fun _=>α) (fun _=>ρ) (fun _=>hα) (fun i=>hr .real (ρ i)) hr tx

/-- Comprehension of each fixed type's source-visible candidate. In
particular, it produces a model real usable in the original
impredicative specialization rule. -/
theorem semSet (t : Ty) (ht : typeF t=true) (α : Dict (Rel B)) (ρ : Nat→Nat)
    (hα : ∀ i,α 0 i=Mem B (ρ i)) :
    ∃ A : Nat,Mem B A=CostSem B t α := by
  obtain ⟨A,hA⟩:=(unaryPredicate (semUnaryVisible t ht α ρ hα)).comprehension B.enough
  refine ⟨A,funext fun v=>propext ?_⟩
  simpa only [Mem,lit_raw] using hA (raw v)

theorem numeralSem (α : Dict (Rel B)) (n : Q B) : CostSem B N α (nodeM 1 [n]) := by
  refine ⟨by unfold nodeM;exact Aperture.PRA.Equations.nz _,?_⟩
  intro A hA
  change Arrow (Arrow (Mem B A) (Mem B A)) (Arrow (Mem B A) (Mem B A)) (nodeM 1 [n])
  exact numeralArrow (memVisible A) n

theorem drawSem (α : Dict (Rel B)) (hα : ∀ i,Candidate (α 0 i)) :
    CostSem B N α (Join (nodeM 0 [])) :=
  (semCandidate N rfl α hα).2 _ (fun n=>⟨_,nodeM 1 [n],allNumeralsReceiptM n,numeralSem α n⟩)

#print axioms semCandidate
#print axioms semSeen
#print axioms semSet
#print axioms drawSem
end
end FiniteOrderAnalysis.HenkinCostAccessibility
