import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCostConcreteTrie
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical
namespace ClassicalBuchholz.DecoratedWordNumeric
open Aperture.Bridge Aperture.Code
open FiniteTrace.LazyNumeric

def costMarkPR (r : PR 3) : PR 3 :=
  let a : PR 3:=.proj 1
  let b : PR 3:=.proj 2
  let t:=field 0 a
  let u:=field 0 b
  let x:=field 1 a
  let y:=field 1 b
  let yes := inc (.zero : PR 3)
  ltIf t u yes (eqIf t u
    (chooseZero u (ltIf x y yes .zero) (three (FiniteOrderAnalysis.HenkinDecoratedWords.alphaPR r) (.proj 0) x y))
    .zero)

def costHistoryPR (r : PR 3) : PR 3 := lexPR true (costMarkPR r)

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
open Aperture.PRA (Z O at3)
noncomputable section
variable {B : Base}

theorem alphaExactC {R : Q B→Q B→Prop} (C : Lex false R) (r : PR 3) (p : Q B)
    (hb : ∀ a b,R a b↔at3 r p a b=O) (irr : ∀ a,¬R a a)
    (a b : Q B) : Alphabet.before C a b↔at3 (alphaPR r) p a b=O := by
  have hlex := exactLex C r p hb irr a b
  have len (a : Q B) : Aperture.PRA.at1 lengthCode a=length a := rfl
  have one : (O : Q B)=S 0 := by rw [Aperture.PRA.O,succExact,zeroExact]
  have zero : (Z : Q B)≠O := by rw [one,zeroExact];exact (S_ne_zero _).symm
  unfold Alphabet.before alphaPR at3
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
    Fin.cases_succ,show (1 : Fin 3)=Fin.succ 0 by rfl,show (2 : Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    len,packedLT,Aperture.PRA.incE,Aperture.PRA.Equations.zero]
  by_cases h:length a<length b
  · simp [h,Aperture.PRA.O]
  · rw [ite_eq_right h,Aperture.PRA.Packed.eqIfE']
    simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
      Fin.cases_succ,show (1 : Fin 3)=Fin.succ 0 by rfl,show (2 : Fin 3)=Fin.succ (Fin.succ 0) by rfl,len]
    by_cases e:length a=length b
    · simp only [h,false_or]
      rw [ite_eq_left e]
      exact ⟨fun x=>hlex.mp x.2,fun x=>⟨e,hlex.mpr x⟩⟩
    · simp [h,e,Aperture.PRA.Equations.zero,zero]

theorem markExact {R : Q B→Q B→Prop} (C : Lex false R) (r : PR 3) (p : Q B)
    (hb : ∀ a b,R a b↔at3 r p a b=O) (irr : ∀ a,¬R a a)
    (a b : Q B) : MarkBefore C a b↔at3 (costMarkPR r) p a b=O := by
  have zero : (Z : Q B)≠O := Aperture.PRA.Equations.nz _ |> Ne.symm
  unfold MarkBefore costMarkPR at3
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  simp only [fieldE',Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
    Fin.cases_succ,show (1 : Fin 3)=Fin.succ 0 by rfl,show (2 : Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    packedLT,Aperture.PRA.incE,Aperture.PRA.Equations.zero]
  by_cases h : fieldM 0 a<fieldM 0 b
  · simp [h,Aperture.PRA.O]
  · rw [ite_eq_right h,Aperture.PRA.Packed.eqIfE']
    simp only [fieldE',Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
      Fin.cases_succ,show (1 : Fin 3)=Fin.succ 0 by rfl,show (2 : Fin 3)=Fin.succ (Fin.succ 0) by rfl]
    by_cases e : fieldM 0 a=fieldM 0 b
    · rw [ite_eq_left e,Aperture.PRA.chooseE,FiniteTrace.LazyNumeric.condIf]
      simp only [fieldE',Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
        Fin.cases_succ,show (1 : Fin 3)=Fin.succ 0 by rfl,show (2 : Fin 3)=Fin.succ (Fin.succ 0) by rfl]
      by_cases z : fieldM 0 b=Z
      · rw [ite_eq_left z,ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
        simp only [fieldE',Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
          Fin.cases_succ,show (1 : Fin 3)=Fin.succ 0 by rfl,show (2 : Fin 3)=Fin.succ (Fin.succ 0) by rfl,
          packedLT,Aperture.PRA.incE,Aperture.PRA.Equations.zero]
        by_cases k : fieldM 1 a<fieldM 1 b
        · simp [h,e,z,k,Aperture.PRA.O]
        · simp [h,e,z,k,zero,show ¬(Z:Q B)<Z from Numerics.not_lt (Numerics.le_refl _)]
      · rw [ite_eq_right z,FiniteTrace.LazyNumeric.threeE]
        simp only [fieldE',Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
          Fin.cases_succ,show (1 : Fin 3)=Fin.succ 0 by rfl,show (2 : Fin 3)=Fin.succ (Fin.succ 0) by rfl,h,e,z,false_or,true_and,not_false_eq_true]
        rw [←alphaExactC C r p hb irr (fieldM 1 a) (fieldM 1 b)]
        constructor
        · rintro (h0|⟨hf,_⟩|⟨_,h0⟩)
          · exact False.elim (Numerics.not_lt (Numerics.le_refl _) h0)
          · exact False.elim hf
          · exact h0
        · exact fun h0=>.inr (.inr ⟨z,h0⟩)
    · simp [e,h,Aperture.PRA.Equations.zero,zero]

theorem markIrrefl {R : Q B→Q B→Prop} (C : Lex false R) (lin : RelativeCompare.LinearBase R) :
    ∀ a,¬MarkBefore C a a := by
  intro a
  unfold MarkBefore
  rintro (h|⟨_,⟨_,h⟩|⟨_,h⟩⟩)
  · exact Numerics.not_lt (Numerics.le_refl _) h
  · exact Numerics.not_lt (Numerics.le_refl _) h
  · exact (Alphabet.linear C lin).irrefl _ h

theorem costHistoryExact {R : Q B→Q B→Prop} (C : Lex false R)
    (D : Lex true (MarkBefore C)) (r : PR 3) (p : Q B)
    (hb : ∀ a b,R a b↔at3 r p a b=O) (lin : RelativeCompare.LinearBase R)
    (a b : Q B) : D.lt a b↔at3 (costHistoryPR r) p a b=O :=
  exactLex D (costMarkPR r) p (markExact C r p hb lin.irrefl) (markIrrefl C lin) a b

#print axioms costHistoryExact
end
end FiniteOrderAnalysis.HenkinCostAccessibility
