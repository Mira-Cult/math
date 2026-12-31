import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.MasterCutHost
import GradedClocks.Internal.ApertureWideOmega
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.PRA
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open ClassicalBuchholz.FullNumeric.ModelSyntax (threeE)
open ClassicalBuchholz.DecoratedWordNumeric.ModelSyntax
open ClassicalBuchholz.DecoratedWordNumeric (allIncreasingPR digitPR)
open FiniteOrderAnalysis.HenkinDecoratedWords
open OrdinalAnalysis

/-- One width-uniform acceptance code for packed (grade,width,digits). -/
def dynamicAccept : PR 1 :=
  let z : PR 1 := .proj 0
  let q:=one second z
  Aperture.Graded.Wide.Dynamic.accept (one first z) (one first q) (one second q)

def dynamicHistoryValid (r : PR 3) : PR 3 :=
  let p : PR 3:=.proj 0
  let z : PR 3:=.proj 1
  let w : PR 3:=.proj 2
  eqIf (two (allIncreasingPR r) p w) (inc .zero)
    (one dynamicAccept (pair (one first z) (pair (one second z) (two digitPR .zero w)))) .zero

def dynamicPayloadValid (r : PR 3) : PR 3 :=
  let p : PR 3:=.proj 0
  let z : PR 3:=.proj 1
  let t : PR 3:=.proj 2
  let i:=one first t
  let w:=one second t
  eqIf i .zero (ParameterFreeReaders.Buchholz.three (dynamicHistoryValid r) p z w)
    (eqIf i (constant 1) (eqIf w .zero (inc .zero) .zero) .zero)

def indexSupport (s : PR 2) : PR 2 := two s (.proj 0) (one second (.proj 1))
def indexBefore (c : PR 3) : PR 3 :=
  let p : PR 3:=.proj 0
  let t : PR 3:=.proj 1
  let u : PR 3:=.proj 2
  let i:=one first t
  let j:=one first u
  ltIf i j (inc .zero)
    (eqIf i j (ParameterFreeReaders.Buchholz.three c p (one second t) (one second u)) .zero)

def masterRowValid (r : PR 3) : PR 3 :=
  let p : PR 3:=.proj 0
  let d : PR 3:=.proj 1
  let t : PR 3:=.proj 2
  let g:=one first t
  ltIf d g .zero (ParameterFreeReaders.Buchholz.three (dynamicPayloadValid r) p
    (pair g (sub d g)) (one second t))

def masterValid (r : PR 3) : PR 2 :=
  let p : PR 2:=.proj 0
  let t : PR 2:=.proj 1
  ParameterFreeReaders.Buchholz.three (masterRowValid r) p (one first t) (one second t)

namespace Codes
def flatPayload : Codes := prefixed (history 0 0) empty
def flatMasterBlocks : Codes :=
  ⟨indexSupport (indexSupport flatPayload.support),masterValid,fun r=>indexBefore (indexBefore (flatPayload.before r))⟩
def flatMaster : Codes := sum omega flatMasterBlocks
end Codes

namespace Host
open ClassicalBuchholz.DecoratedWordNumeric.Host

private theorem cons0 {n:Nat} (a:Nat) (f:Fin n→Nat) : cons a f 0=a := rfl
private theorem consS {n:Nat} (a:Nat) (f:Fin n→Nat) (i:Fin n) : cons a f i.succ=f i := rfl

theorem dynamicAcceptExact (g d w : Nat) :
    unary dynamicAccept (encode g (encode d w)) = unary (Aperture.Graded.Code.legalCode g d) w := by
  unfold dynamicAccept
  rw [Aperture.Graded.Wide.Dynamic.acceptSpec,Aperture.Graded.Code.legalCodeExact]
  unfold unary
  simp only [runOne,runFirst,runSecond,PR.eval,cons0,consS,decoded]
  have e : Aperture.Graded.Code.legal g d Aperture.Graded.start (Aperture.KB.unpack w) =
    Aperture.KB.valid (Aperture.Graded.cap g d true) (Aperture.KB.unpack w) :=
    Aperture.Graded.Code.legalExact g d Aperture.Graded.start (Aperture.Graded.accessible (Aperture.Graded.clockStops g d)) _
  rw [e]

theorem dynamicHistoryExact (r : PR 3) (p g d w : Nat) :
    at3 (dynamicHistoryValid r) p (encode g d) w=at2 (validPR g d r) p w := by
  unfold dynamicHistoryValid validPR at3 at2
  simp only [eqIfE',Equations.zero,twoE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl,show (1:Fin 3)=Fin.succ 0 by rfl,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,constE,Aperture.PRA.lit,incE,pairE]
  rw [←pairNat g d,fstPair,sndPair,pairNat,pairNat]
  change (if allIncreasing r p w=1 then unary dynamicAccept (encode g (encode d (digit w))) else 0)=_
  rw [dynamicAcceptExact]
  rfl

theorem dynamicPayloadExact (r : PR 3) (p g d t : Nat) :
    at3 (dynamicPayloadValid r) p (encode g d) t=at2 ((block g d).valid r) p t := by
  let i:=(decode t).1
  let w:=(decode t).2
  have e:encode i w=t:=encoded t
  rw [←e]
  change at3 (dynamicPayloadValid r) p (encode g d) (encode i w)=at2 (validSum (validPR g d r) _) p (encode i w)
  rw [validSumNat]
  unfold dynamicPayloadValid at3
  simp only [eqIfE',Equations.zero,threeE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    constE,Aperture.PRA.lit,incE]
  rw [←pairNat i w,fstPair,sndPair]
  change (if i=0 then at3 (dynamicHistoryValid r) p (encode g d) w else if i=1 then (if w=0 then 1 else 0) else 0)=_
  by_cases h:i=0
  · simp only [h,ite_true]
    exact dynamicHistoryExact r p g d w
  · by_cases h1:i=1
    · simp [h,h1]
    · by_cases h2:i=2
      · simp [h,h1,h2,Codes.empty]
        rfl
      · simp [h,h1,h2]

theorem indexSupportNat (s : PR 2) (a i w : Nat) :
    at2 (indexSupport s) a (encode i w)=at2 s a w := by
  unfold at2 indexSupport
  simp only [twoE,oneE,gE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl]
  rw [←pairNat i w,sndPair]
  rfl

theorem indexBeforeNat (r : PR 3) (p i j w v : Nat) :
    at3 (indexBefore r) p (encode i w) (encode j v)=
      if i<j then 1 else if i=j then at3 r p w v else 0 := by
  unfold indexBefore at3
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  simp only [eqIfE',Equations.zero,threeE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    incE,nativePackedLT]
  rw [←pairNat i w,←pairNat j v,fstPair,sndPair,fstPair,sndPair]
  rfl

theorem indexBeforeIff (r : PR 3) (p i j a b : Nat) :
    at3 (indexBefore r) p (encode i a) (encode j b)=1↔i<j∨i=j∧at3 r p a b=1 := by
  rw [indexBeforeNat]
  by_cases h:i<j
  · simp [h]
  · by_cases e:i=j <;> simp [h,e]

theorem masterRowValidNat (r : PR 3) (p d g w : Nat) :
    at3 (masterRowValid r) p d (encode g w)=
      if d<g then 0 else at2 ((block g (d-g)).valid r) p w := by
  unfold at3 masterRowValid
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  simp only [Equations.zero,threeE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    nativePackedLT,pairE,subE]
  rw [←pairNat g w,fstPair,sndPair,pairNat]
  by_cases h:d<g
  · rw [ite_eq_left h,ite_eq_left h];rfl
  · rw [ite_eq_right h,ite_eq_right h]
    have subNat (a b : Nat) : a ⊖ₚ b=a-b:=by
      induction b with
      | zero=>exact subZ _
      | succ b ih=>
        rw [show b+1=S b by rfl,subS,ih]
        have pe : ∀ n : Nat, P n=n-1:=by
          intro n;cases n with
          | zero=>exact predZ
          | succ n=>exact predS n
        rw [pe]
        change a-b-1=a-(b+1)
        omega
    rw [subNat]
    exact dynamicPayloadExact r p g (d-g) w

theorem masterValidNat (r : PR 3) (p d g w : Nat) :
    at2 (masterValid r) p (encode d (encode g w))=
      if d<g then 0 else at2 ((block g (d-g)).valid r) p w := by
  conv_lhs => unfold masterValid at2
  simp only [threeE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl]
  rw [←pairNat d (encode g w),fstPair,sndPair]
  exact masterRowValidNat r p d g w

#print axioms dynamicHistoryExact
#print axioms masterValidNat
end Host
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation

