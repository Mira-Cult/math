import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeWordHost
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HostBoundedPR
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinUNumericLegal
set_option autoImplicit false
namespace ClassicalBuchholz.RelativeWordHost
open ParameterFreeReaders.Buchholz.Relative
open Aperture.Bridge Aperture.Batch Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.FullNumeric.ModelSyntax (node rawCases at4 threeE fourE table2M course2M table2Entry tableLookupM nodeArg nodeTail nodeNonzero)
open ClassicalBuchholz.RelativeNumeric.ModelSyntax (ltIfM)
open FiniteOrderAnalysis.HenkinRelativeWordOrder.Literal
open FiniteOrderAnalysis.HenkinBoundedPR
open scoped Aperture.PRA.Packed
noncomputable section

theorem genCodeBound (w : Word Nat) (j : Nat) (h : positive w) :
    ∀ a∈gen j w,wordCode a<wordCode w := by
  induction w with
  | zero=>simp [gen]
  | atom x t it=>
    intro a ha
    exact Nat.lt_trans (it h a ha) (childBound 0 x (wordCode t)).2
  | pos i b t ib it=>
    intro a ha
    have bd:=childBound i (wordCode b) (wordCode t)
    simp only [gen,List.mem_append] at ha
    rcases ha with ha|ha
    · by_cases e:i < j
      · simp [e] at ha
      · simp [e] at ha
        rcases ha with rfl|ha
        · exact bd.1
        · exact Nat.lt_trans (ib h.2.1 a ha) bd.1
    · exact Nat.lt_trans (it h.2.2 a ha) bd.2

theorem genPositive (w : Word Nat) (i : Nat) (hw : positive w) :
    ∀ a ∈ gen i w,positive a := by
  induction w with
  | zero=>simp [gen]
  | atom x t ih=>exact ih hw
  | pos j u t iu it=>
    intro a ha
    simp only [gen,List.mem_append] at ha
    rcases ha with ha|ha
    · by_cases e:j < i
      · simp [e] at ha
      · simp [e] at ha
        rcases ha with rfl|ha
        · exact hw.2.1
        · exact iu hw.2.1 a ha
    · exact it hw.2.2 a ha

theorem allGenWord (r : PR 3) (p i : Nat) (w : Word Nat) (hw : positive w)
    (irr : ∀ a,¬baseRel r p a a) :
    at3 (allGenPR r) p i (wordCode w)=1↔∀ a∈gen i w,Before (baseRel r p) a w := by
  let args : Fin 3→Nat := cons p (cons i (cons (wordCode w) Fin.elim0))
  have e : at3 (allGenPR r) p i (wordCode w)=hostAll (genCheck r) (wordCode w) args := by
    unfold allGenPR at3
    rw [fourE]
    rfl
  rw [e,(hostAllExact (genCheck r) args (wordCode w)).2]
  have check (q : Nat) : hostVal (genCheck r) q args=1↔
      (at3 generatorPR (wordCode w) i q=1→ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare r p q (wordCode w)=1) := by
    change at4 (genCheck r) q p i (wordCode w)=1↔_
    unfold at4 genCheck
    simp only [eqIfE',threeE,incE,Equations.zero,Equations.proj,Aperture.PRA.push,
      Fin.cases_zero,Fin.cases_succ,show (1:Fin 4)=Fin.succ 0 by rfl,
      show (2:Fin 4)=Fin.succ (Fin.succ 0) by rfl,
      show (3:Fin 4)=Fin.succ (Fin.succ (Fin.succ 0)) by rfl]
    change (if at3 generatorPR (wordCode w) i q=O then
      if ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare r p q (wordCode w)=O then O else Z else O)=1↔_
    rw [natO,natZ]
    by_cases a:at3 generatorPR (wordCode w) i q=1 <;> by_cases b:ClassicalBuchholz.RelativeNumeric.ModelSyntax.compare r p q (wordCode w)=1 <;> simp only [a,b,ite_true,ite_false,Nat.zero_ne_one,eq_self, true_implies,false_implies]
  constructor
  · intro h a ha
    have posA:=genPositive w i hw a ha
    exact (compareWord r p irr a w posA hw).mp
      ((check _).mp (h _ (genCodeBound w i hw a ha)) ((generatorWord w hw i _).mpr ⟨a,ha,rfl⟩))
  · intro h q _
    apply (check q).mpr
    intro hq
    obtain ⟨a,ha,e⟩:=(generatorWord w hw i q).mp hq
    have posA:=genPositive w i hw a ha
    rw [←e]
    exact (compareWord r p irr a w posA hw).mpr (h a ha)

#print axioms genCodeBound
#print axioms allGenWord
end
end ClassicalBuchholz.RelativeWordHost
