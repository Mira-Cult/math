import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostLiteralBlock
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical
namespace ClassicalBuchholz.DecoratedWordNumeric
open Aperture.Bridge Aperture.Code FiniteTrace.LazyNumeric

/-- Disjoint numerical sum; the first pair coordinate is the block
number. Different block indices use numerical order. -/
def costSumPR (A C : PR 3) : PR 3 :=
  let p : PR 3 := .proj 0
  let i := one first (.proj 1 : PR 3)
  let j := one first (.proj 2 : PR 3)
  let a := one second (.proj 1 : PR 3)
  let b := one second (.proj 2 : PR 3)
  ltIf i j (inc .zero)
    (eqIf i j (chooseZero j (three A p a b) (three C p a b)) .zero)

def costNaturalPR : PR 3 := ltIf (.proj 1) (.proj 2) (inc .zero) .zero

def costRosterPR (r : PR 3) : List Nat→PR 3
  | []=> .zero
  | e::es=>costSumPR (costBlockPR e r) (costRosterPR r es)

def costCutPR (r : PR 3) (es : List Nat) : PR 3 :=
  costSumPR costNaturalPR (costRosterPR r es)

end ClassicalBuchholz.DecoratedWordNumeric

namespace FiniteOrderAnalysis.HenkinCostAccessibility
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinDecoratedWords FiniteOrderAnalysis.HenkinCollapseWellFounded
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.DecoratedWordNumeric
open FiniteTrace.LazyNumeric
open Aperture.PRA.Packed
open Aperture.PRA (Z O at1 at3)
noncomputable section
variable {B : Base}

theorem costSumExact (A C : PR 3) (p y x : Q B) :
    at3 (costSumPR A C) p y x=O ↔ F y<F x ∨ (F y=F x ∧
      (if F x=Z then at3 A p (G y) (G x)=O else at3 C p (G y) (G x)=O)) := by
  have nz : (Z:Q B)≠O := (Aperture.PRA.Equations.nz (Z:Q B)).symm
  unfold costSumPR at3
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,packedLT,Aperture.PRA.incE,
    Aperture.PRA.Equations.zero]
  change (if F y<F x then O else _)=O↔_
  by_cases h : F y<F x
  · simp [h]
  · rw [ite_eq_right h,Aperture.PRA.Packed.eqIfE']
    simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,
      Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,
      show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]
    change (if F y=F x then _ else Aperture.PRA.eval .zero _)=O↔_
    by_cases e : F y=F x
    · rw [ite_eq_left e,Aperture.PRA.chooseE,condIf]
      simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,
        Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,
        show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,threeE,h,e,true_and,false_or]
      change ((if F x=Z then at3 A p (G y) (G x) else at3 C p (G y) (G x))=O) ↔
        F x<F x ∨ (if F x=Z then at3 A p (G y) (G x)=O else at3 C p (G y) (G x)=O)
      by_cases z : F x=Z <;> simp [z,show ¬(F x<F x) from Numerics.not_lt (Numerics.le_refl _),
        show ¬(Z:Q B)<Z from Numerics.not_lt (Numerics.le_refl _)]
    · simp [h,e,Aperture.PRA.Equations.zero,nz]

theorem costSumWF (A C : PR 3) (p : Q B)
    (ha : NoBad B (fun y x=>at3 A p y x=O))
    (hc : NoBad B (fun y x=>at3 C p y x=O)) :
    NoBad B (fun y x=>at3 (costSumPR A C) p y x=O) := by
  let fiber (k a b : Q B) := if k=Z then at3 A p a b=O else at3 C p a b=O
  have h : ∀ k,NoBad B (fiber k) := by
    intro k;by_cases e:k=Z
    · simpa [fiber,e] using ha
    · simpa [fiber,e] using hc
  apply NoBad.mono (dependentLexMapNoBad (u:=F) (v:=G)
    (fun _ t=>Term.one Aperture.Code.first t) (fun _ t=>Term.one Aperture.Code.second t)
    (natNoBad B) h)
  intro y x e
  exact (costSumExact A C p y x).mp e

theorem costNaturalWF (p : Q B) : NoBad B (fun y x=>at3 costNaturalPR p y x=O) := by
  apply NoBad.mono (natNoBad B)
  intro y x h
  unfold costNaturalPR at3 at h
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM] at h
  simp only [Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,packedLT,
    Aperture.PRA.incE,Aperture.PRA.Equations.zero] at h
  by_cases e:y<x
  · exact e
  · rw [ite_eq_right e] at h
    exact False.elim (Aperture.PRA.Equations.nz _ h.symm)

def certSourceCode (c : FiniteTrace.OperatorCertificate.Cert) :=
  exprCode (FiniteTrace.StructuralMajorant.emit (FiniteTrace.OperatorCertificate.source c))

def Accepted0 (c : FiniteTrace.OperatorCertificate.Cert) :=
  ∃ a,FiniteTrace.OperatorCertificate.infer 0 [] c=some a

theorem costRosterWF {R : Q B→Q B→Prop} (rv : BinaryVisible B R) (wf : NoBad B R)
    (lin : RelativeCompare.LinearBase R) (r : PR 3) (p : Q B)
    (hb : ∀ a b,R a b↔at3 r p a b=O) (cs : List FiniteTrace.OperatorCertificate.Cert)
    (accepted : ∀ c∈cs,Accepted0 c) :
    NoBad B (fun y x=>at3 (costRosterPR r (cs.map certSourceCode)) p y x=O) := by
  induction cs with
  | nil=>
    rintro ⟨A,⟨x,hx⟩,step⟩
    obtain ⟨_,_,h⟩:=step x hx
    change at3 (.zero : PR 3) p _ _=O at h
    rw [at3,Aperture.PRA.Equations.zero] at h
    exact Aperture.PRA.Equations.nz _ h.symm
  | cons c t ih=>
    obtain ⟨a,hc⟩:=accepted c List.mem_cons_self
    exact costSumWF _ _ p (gradeZeroLiteralBlock c hc rv wf lin r p hb)
      (ih (fun c h=>accepted c (List.mem_cons_of_mem _ h)))

theorem costCutWF {R : Q B→Q B→Prop} (rv : BinaryVisible B R) (wf : NoBad B R)
    (lin : RelativeCompare.LinearBase R) (r : PR 3) (p : Q B)
    (hb : ∀ a b,R a b↔at3 r p a b=O) (cs : List FiniteTrace.OperatorCertificate.Cert)
    (accepted : ∀ c∈cs,Accepted0 c) :
    NoBad B (fun y x=>at3 (costCutPR r (cs.map certSourceCode)) p y x=O) :=
  costSumWF _ _ p (costNaturalWF p) (costRosterWF rv wf lin r p hb cs accepted)

#print axioms costCutWF
end
end FiniteOrderAnalysis.HenkinCostAccessibility
