import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinNumericParameter
set_option autoImplicit false
set_option linter.unusedSimpArgs false -- uniform branch simplification
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullNumeric.ModelSyntax (threeE)
open ParameterFreeReaders.Buchholz (three)
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base}
namespace NumericInterpretation

open Aperture.Code in
def supportSum (a c : PR 2) : PR 2 :=
  let p : PR 2 := .proj 0
  let t : PR 2 := .proj 1
  let i := one first t
  let w := one second t
  eqIf i .zero (two a p w) (eqIf i (constant 2) (two c p w) .zero)

open Aperture.Code in
def validSum (a c : PR 2) : PR 2 :=
  let p : PR 2 := .proj 0
  let t : PR 2 := .proj 1
  let i := one first t
  let w := one second t
  eqIf i .zero (two a p w)
    (eqIf i (constant 1) (eqIf w .zero (inc .zero) .zero)
      (eqIf i (constant 2) (two c p w) .zero))

open Aperture.Code in
def beforeSum (a c : PR 3) : PR 3 :=
  let p : PR 3 := .proj 0
  let t : PR 3 := .proj 1
  let u : PR 3 := .proj 2
  let i := one first t
  let j := one first u
  let w := one second t
  let v := one second u
  ltIf i j (inc .zero)
    (eqIf i j (eqIf i .zero (three a p w v)
      (eqIf i (constant 2) (three c p w v) .zero)) .zero)

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem supportSumEval (a c : PR 2) (p t : Q B) :
    at2 (supportSum a c) p t=if left t=0 then at2 a p (right t)
      else if left t=Numerics.S (Numerics.S 0) then at2 c p (right t) else 0 := by
  unfold at2 supportSum
  simp only [eqIfE',Equations.zero,twoE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl,constE,Aperture.PRA.lit,succExact,zeroExact]
  rfl

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem validSumEval (a c : PR 2) (p t : Q B) :
    at2 (validSum a c) p t=if left t=0 then at2 a p (right t)
      else if left t=Numerics.S 0 then (if right t=0 then Aperture.PRA.O else 0)
      else if left t=Numerics.S (Numerics.S 0) then at2 c p (right t) else 0 := by
  unfold at2 validSum
  simp only [eqIfE',Equations.zero,twoE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl,constE,Aperture.PRA.lit,incE,succExact,zeroExact]
  have oe : (Aperture.PRA.O : Q B)=Numerics.S 0 := by unfold Aperture.PRA.O;rw [succExact,zeroExact]
  rw [oe]
  rfl

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem beforeSumEval (a c : PR 3) (p t u : Q B) :
    at3 (beforeSum a c) p t u=if left t < left u then Aperture.PRA.O
      else if left t=left u then
        if left t=0 then at3 a p (right t) (right u)
        else if left t=Numerics.S (Numerics.S 0) then at3 c p (right t) (right u) else 0
      else 0 := by
  unfold at3 beforeSum
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  simp only [eqIfE',Equations.zero,threeE,oneE,fE,gE,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    constE,Aperture.PRA.lit,incE,succExact,zeroExact,packedLT]
  have oe : (Aperture.PRA.O : Q B)=Numerics.S 0 := by unfold Aperture.PRA.O;rw [succExact,zeroExact]
  rw [oe]
  rfl

def prefixSum {A C : Parameter B} (a : NumericInterpretation A) (c : NumericInterpretation C) :
    NumericInterpretation (PrefixSum.parameter A C) where
  supportCode:=supportSum a.supportCode c.supportCode
  validCode:=fun r=>validSum (a.validCode r) (c.validCode r)
  beforeCode:=fun r=>beforeSum (a.beforeCode r) (c.beforeCode r)
  supportExact:=by
    intro p t
    rw [supportSumEval]
    change PrefixSum.support A C p t↔_
    unfold PrefixSum.support
    have nz:(0:Q B)≠Aperture.PRA.O := by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
    by_cases h:left t=0
    · simp [h,a.supportExact,Ne.symm (PrefixSum.s0 (B:=B))]
    · by_cases g:left t=Numerics.S (Numerics.S 0)
      · simp [h,g,c.supportExact]
      · simp [h,g,nz]
  supportBound:=by
    intro p t h
    change PrefixSum.support A C p t at h
    rcases h with ⟨_,h⟩|⟨_,h⟩
    · exact Numerics.le_trans (a.supportBound _ _ h) (ExposureTables.rightLe t)
    · exact Numerics.le_trans (c.supportBound _ _ h) (ExposureTables.rightLe t)
  validExact:=by
    intro r H p lin eq t
    rw [validSumEval]
    change PrefixSum.valid A C H t↔_
    unfold PrefixSum.valid
    have nz:(0:Q B)≠Aperture.PRA.O := by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
    by_cases h:left t=0
    · simp [h,a.validExact r H p lin eq,Ne.symm (PrefixSum.s0 (B:=B)),Ne.symm (PrefixSum.z1 (B:=B))]
    · by_cases g:left t=Numerics.S 0
      · by_cases e:right t=0 <;> simp [h,g,e,nz,Ne.symm (PrefixSum.s1 (B:=B))]
      · by_cases k:left t=Numerics.S (Numerics.S 0)
        · simp [h,g,k,c.validExact r H p lin eq]
        · simp [h,g,k,nz]
  beforeExact:=by
    intro r H p lin eq t u
    rw [beforeSumEval]
    change PrefixSum.before A C H t u↔_
    unfold PrefixSum.before
    have nz:(0:Q B)≠Aperture.PRA.O := by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
    by_cases h:left t<left u
    · simp [h]
    · by_cases e:left t=left u
      · by_cases g:left t=0
        · simp [←e,g,Ne.symm (PrefixSum.s0 (B:=B)),a.beforeExact r H p lin eq,
            Numerics.not_lt (Numerics.le_refl (left t)), Numerics.not_lt (Numerics.le_refl (0:Q B)), Numerics.not_lt (Numerics.le_refl (Numerics.S (Numerics.S (0:Q B))))]
        · by_cases k:left t=Numerics.S (Numerics.S 0)
          · simp [←e,g,k,c.beforeExact r H p lin eq,Numerics.not_lt (Numerics.le_refl (left t)), Numerics.not_lt (Numerics.le_refl (0:Q B)), Numerics.not_lt (Numerics.le_refl (Numerics.S (Numerics.S (0:Q B))))]
          · simp [←e,g,k,nz,Numerics.not_lt (Numerics.le_refl (left t)), Numerics.not_lt (Numerics.le_refl (0:Q B)), Numerics.not_lt (Numerics.le_refl (Numerics.S (Numerics.S (0:Q B))))]
      · simp [h,e,nz]

#print axioms prefixSum
end NumericInterpretation
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder

