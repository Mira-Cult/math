import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.DecoratedWordHost
set_option autoImplicit false
open scoped Classical Aperture.PRA.Packed
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.DecoratedWordNumeric.Host
open ClassicalBuchholz.FullNumeric.ModelSyntax (threeE)
open OrdinalAnalysis

theorem supportSumNat (a c : PR 2) (p i w : Nat) :
    at2 (supportSum a c) p (encode i w) =
      if i=0 then at2 a p w else if i=2 then at2 c p w else 0 := by
  unfold at2 supportSum
  simp only [eqIfE',Equations.zero,twoE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl,constE,Aperture.PRA.lit]
  rw [←pairNat i w,fstPair,sndPair]
  rfl

theorem validSumNat (a c : PR 2) (p i w : Nat) :
    at2 (validSum a c) p (encode i w) =
      if i=0 then at2 a p w else if i=1 then (if w=0 then 1 else 0)
        else if i=2 then at2 c p w else 0 := by
  unfold at2 validSum
  simp only [eqIfE',Equations.zero,twoE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl,constE,Aperture.PRA.lit,incE]
  rw [←pairNat i w,fstPair,sndPair]
  rfl

theorem cutValidNat (v : PR 2) (p i w : Nat) :
    at2 (cutValid noSeparator v) p (encode i w) =
      if i=1 then 0 else at2 v p (encode i w) := by
  unfold at2 cutValid
  simp only [eqIfE',Equations.zero,oneE,incE,Equations.proj,Aperture.PRA.push,
    show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,Fin.cases_zero]
  change (if unary noSeparator (encode i w)=1 then _ else 0)=_
  have hs : unary noSeparator (encode i w)=if i=1 then 0 else 1 := by
    unfold unary noSeparator
    rw [runEq,runOne,runInc]
    change (if unary first (encode i w)=1 then 0 else 1)=_
    rw [runFirst,decoded]
  rw [hs]
  by_cases h:i=1 <;> simp [h]

theorem nativePackedLT (x y : Nat) : x<ₚy↔x<y := by
  have subNat (a b : Nat) : a ⊖ₚ b = a-b := by
    induction b with
    | zero => exact subZ _
    | succ b ih =>
      rw [show b+1=S b by rfl,subS,ih]
      have pe : ∀ n : Nat, P n=n-1 := by
        intro n
        cases n with
        | zero => exact predZ
        | succ n => exact predS n
      rw [pe]
      change a-b-1=a-(b+1)
      omega
  unfold LTh LEq
  rw [subNat]
  change x+1-y=0↔x<y
  omega

theorem beforeSumNat (a c : PR 3) (p i j w v : Nat) :
    at3 (beforeSum a c) p (encode i w) (encode j v)=
      if i<j then 1 else if i=j then if i=0 then at3 a p w v
        else if i=2 then at3 c p w v else 0 else 0 := by
  unfold at3 beforeSum
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  simp only [eqIfE',Equations.zero,threeE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    constE,Aperture.PRA.lit,incE,nativePackedLT]
  rw [←pairNat i w,←pairNat j v,fstPair,sndPair,fstPair,sndPair]
  rfl

end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
