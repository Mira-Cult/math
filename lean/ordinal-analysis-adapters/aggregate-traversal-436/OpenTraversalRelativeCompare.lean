import OpenTraversalModelRelabel

/-! Relative address comparison directly on the atom values of the
decorated tree, with an arbitrary literal PR atom relation. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.ModelAddress NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code FiniteTrace.PRCourse
def relativeCompareStep (atom : PR 2) : PR 2 :=
  let a := one first (.proj 0)
  let b := one second (.proj 0)
  let ta := addrTag a
  let tb := addrTag b
  let ca := addrPayload a
  let cb := addrPayload b
  chooseZero a .zero (chooseZero b .zero
    (eqIf ta (constant 0)
      (eqIf tb (constant 0) (addrPrev ca cb) (eqIf tb (constant 1) (constant 1) .zero))
      (eqIf ta (constant 1) (eqIf tb (constant 1) (addrPrev ca cb) .zero)
        (eqIf ta (constant 2) (eqIf tb (constant 2) (addrLexStep a b) .zero)
          (eqIf ta (constant 3) (eqIf tb (constant 4) (constant 1) .zero)
            (eqIf ta (constant 4) (eqIf tb (constant 4) (addrLexStep a b) .zero)
              (eqIf ta (constant 5)
                (eqIf tb (constant 5)
                  (let x:=addrChild₀ a
                    let y:=addrChild₀ b
                    let px:=one parityPR x
                    let py:=one parityPR y
                    eqIf px .zero
                      (eqIf py .zero (two atom (one halfPR x) (one halfPR y)) (constant 1))
                      (eqIf py .zero .zero
                        (ltIf x y (constant 1) (eqIf x y (addrPrev (addrChild₁ a) (addrChild₁ b)) .zero))))
                  .zero) .zero)))))))

def relativeComparePR (atom : PR 2) : PR 2 :=
  one (coursePR (relativeCompareStep atom)) (pair (.proj 0) (.proj 1))


variable {M : Type} [Ops M] [Model M]
local notation "Z" => (Z:M)
local notation "O" => (O:M)
def relativeM (p : PR 2) (a b : M) := at2 (relativeComparePR p) a b

theorem relativeCourse (p : PR 2) (a b : M) :
    relativeM p a b=courseM (relativeCompareStep p) (pairN a b) := by
  unfold relativeM relativeComparePR at2
  rw [oneE,pairE,Equations.proj,Equations.proj]
  rfl

noncomputable def relativeResult (atom : M→M→M) (r : M→M→M) (a b : M) : M :=
  if a=Z then Z else if b=Z then Z else
  let ta := ModelAddress.tag a
  let tb := ModelAddress.tag b
  let ca := payload a
  let cb := payload b
  let lex := if r (child0 a) (child0 b)=Z then
      if child0 a=child0 b then r (child1 a) (child1 b) else Z else O
  if ta=lit 0 then
    if tb=lit 0 then r ca cb else if tb=lit 1 then O else Z
  else if ta=lit 1 then if tb=lit 1 then r ca cb else Z
  else if ta=lit 2 then if tb=lit 2 then lex else Z
  else if ta=lit 3 then if tb=lit 4 then O else Z
  else if ta=lit 4 then if tb=lit 4 then lex else Z
  else if ta=lit 5 then
    if tb=lit 5 then
      if parity (child0 a)=Z then
        if parity (child0 b)=Z then atom (half (child0 a)) (half (child0 b)) else O
      else if parity (child0 b)=Z then Z
      else if child0 b ≤ₚ child0 a then
        if child0 a=child0 b then r (child1 a) (child1 b) else Z else O
    else Z
  else Z

theorem relativeStepModel (p : PR 2) (t s : M) :
    at2 (relativeCompareStep p) t s=relativeResult (at2 p) (fun a b=>lookup t s a b) (F t) (G t) := by
  unfold relativeCompareStep relativeResult addrLexStep addrChild₀ addrChild₁ addrTag addrPayload
  simp only [at2,chooseModel,eqIfModel,ltModel,evalPrev,oneE,predE,fE,gE,constantModel,twoE,
    Equations.proj,Equations.zero,Aperture.PRA.push,Fin.cases_zero,ModelAddress.tag,payload,child0,child1,addrPayload]
  rfl

theorem relativeLocal (p : PR 2) (a b : M) :
    relativeM p a b=relativeResult (at2 p) (relativeM p) a b := by
  rw [relativeCourse,courseEqM,relativeStepModel,fstPair,sndPair]
  unfold relativeResult
  by_cases ha : a=Z
  · simp [ha]
  by_cases hb : b=Z
  · simp [hb]
  have ba := childBounds ha
  have bb := childBounds hb
  have h0:=priorEarlier (relativeCompareStep p) (pairN a b) (pairN (payload a) (payload b)) (pairMonoStrict ba.1 bb.1)
  have h1:=priorEarlier (relativeCompareStep p) (pairN a b) (pairN (child0 a) (child0 b)) (pairMonoStrict ba.2.1 bb.2.1)
  have h2:=priorEarlier (relativeCompareStep p) (pairN a b) (pairN (child1 a) (child1 b)) (pairMonoStrict ba.2.2 bb.2.2)
  change lookup (pairN a b) (tableM (relativeCompareStep p) (pairN a b)) _ _ = _ at h0
  change lookup (pairN a b) (tableM (relativeCompareStep p) (pairN a b)) _ _ = _ at h1
  change lookup (pairN a b) (tableM (relativeCompareStep p) (pairN a b)) _ _ = _ at h2
  simp only [←relativeCourse] at h0 h1 h2
  simp only [h0,h1,h2]

#print axioms relativeLocal
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH

