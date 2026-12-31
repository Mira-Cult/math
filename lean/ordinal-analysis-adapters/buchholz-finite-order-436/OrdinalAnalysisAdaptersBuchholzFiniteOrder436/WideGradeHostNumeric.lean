import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinWideGradeNumeric
set_option autoImplicit false
set_option linter.unusedSimpArgs false
open scoped Classical Aperture.PRA.Packed
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.FullNumeric.ModelSyntax (threeE)
open ClassicalBuchholz.DecoratedWordNumeric.ModelSyntax
open ClassicalBuchholz.DecoratedWordNumeric (allIncreasingPR digitPR)
open ClassicalBuchholz.DecoratedWordNumeric.Host
open FiniteOrderAnalysis.HenkinDecoratedWords

theorem wideAcceptNat (g d w : Nat) :
    unary (Aperture.Graded.Wide.legalCode g) (encode d w+1)=unary (Aperture.Graded.Code.legalCode g d) w := by
  rw [Aperture.Graded.Wide.legalCodeExact,Aperture.Graded.Code.legalCodeExact]
  have word : Aperture.KB.unpack (encode d w+1)=d::Aperture.KB.unpack w := by
    rw [Aperture.KB.unpack,decoded]
  rw [word]
  have e : Aperture.Graded.Code.legal g d Aperture.Graded.start (Aperture.KB.unpack w)=
      Aperture.KB.valid (Aperture.Graded.cap g d true) (Aperture.KB.unpack w) :=
    Aperture.Graded.Code.legalExact g d Aperture.Graded.start (Aperture.Graded.accessible (Aperture.Graded.clockStops g d)) _
  rw [e]
  rfl

theorem wideHistoryNat (g : Nat) (r : PR 3) (p d w : Nat) :
    at3 (wideHistoryValid g r) p d w=at2 (validPR g d r) p w := by
  unfold wideHistoryValid validPR at3 at2
  simp only [eqIfE',Equations.zero,twoE,oneE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,incE,pairE]
  rw [pairNat]
  change (if allIncreasing r p w=1 then unary (Aperture.Graded.Wide.legalCode g) (encode d (digit w)+1) else 0)=_
  rw [wideAcceptNat]
  rfl

theorem widePayloadNat (g : Nat) (r : PR 3) (p d t : Nat) :
    at3 (widePayloadValid g r) p d t=at2 ((block g d).valid r) p t := by
  let i:=(decode t).1
  let w:=(decode t).2
  have e:encode i w=t:=encoded t
  rw [←e]
  change at3 (widePayloadValid g r) p d (encode i w)=at2 (validSum (validPR g d r) _) p (encode i w)
  rw [validSumNat]
  unfold widePayloadValid at3
  simp only [eqIfE',Equations.zero,threeE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    constE,Aperture.PRA.lit,incE]
  rw [←pairNat i w,fstPair,sndPair]
  change (if i=0 then at3 (wideHistoryValid g r) p d w else if i=1 then (if w=0 then 1 else 0) else 0)=_
  by_cases h:i=0
  · simp only [h,ite_true]
    exact wideHistoryNat g r p d w
  · by_cases h1:i=1
    · simp [h,h1]
    · by_cases h2:i=2
      · simp [h,h1,h2,Codes.empty]
        rfl
      · simp [h,h1,h2]

theorem gradeValidNat (g : Nat) (r : PR 3) (p d w : Nat) :
    at2 (gradeValid g r) p (encode d w)=at2 ((block g d).valid r) p w := by
  conv_lhs => unfold gradeValid at2
  simp only [threeE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl]
  rw [←pairNat d w,fstPair,sndPair]
  exact widePayloadNat g r p d w

#print axioms gradeValidNat
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host

