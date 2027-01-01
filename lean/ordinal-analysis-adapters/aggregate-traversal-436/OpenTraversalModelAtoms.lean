import OpenTraversalModelRelabel

/-! Actual internal support membership and full-support arity guard. -/
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.ModelAddress NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.OrderSemantic.TraversalPath
open Aperture.PRA Aperture.Bridge Aperture.Code FiniteTrace.PRCourse
variable {M : Type} [Ops M] [Model M]
local notation "Z" => (Z:M)
local notation "O" => (O:M)

def atomsM (a i : M) := at2 atomsMemberPR a i

theorem atomsCourse (a i : M) :
    atomsM a i=courseM atomStep (pairN a i) := by
  unfold atomsM atomsMemberPR at2
  rw [oneE,pairE,Equations.proj,Equations.proj]
  rfl

noncomputable def atomLocalResult (r : M→M→M) (a i : M) : M :=
  if a=Z then Z else
  let t:=tag a
  let x:=child0 a
  let y:=child1 a
  let v:=payload a
  let both:=if r x i=O then O else r y i
  if t=Z then r v i else
  if t=lit 1 then r v i else
  if t=lit 2 then both else
  if t=lit 4 then both else
  if t=lit 5 then
    if parity x=Z then if half x=i then O else Z
    else r y i
  else Z

theorem atomStepModel (t s : M) :
    at2 atomStep t s=
    atomLocalResult (fun a i=>priorM t s (pairN a i)) (F t) (G t) := by
  unfold atomStep atomLocalResult addrTag addrPayload addrChild₀ addrChild₁
  simp only [at2,chooseModel,eqIfModel,constantModel,Equations.zero,oneE,predE,fE,gE,
    incE,pairE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,ModelAddress.tag,addrPayload,payload,child0,child1,
    addE,show ∀ a b : PR 2, eval (atomPrev a b) (push t (push s Fin.elim0)) =
      priorM t s (pairN (eval a (push t (push s Fin.elim0))) (eval b (push t (push s Fin.elim0))))
      from fun a b=>atomPrevModel a b t s]
  rfl

theorem atomsLocalModel (a i : M) :
    atomsM a i=atomLocalResult atomsM a i := by
  rw [atomsCourse,courseEqM,atomStepModel,fstPair,sndPair]
  unfold atomLocalResult
  by_cases ha : a=Z
  · simp [ha]
  · have ba:=childBounds ha
    have h0:=priorEarlier atomStep (pairN a i) (pairN (payload a) i) (pairLeftLt ba.1)
    have h1:=priorEarlier atomStep (pairN a i) (pairN (child0 a) i) (pairLeftLt ba.2.1)
    have h2:=priorEarlier atomStep (pairN a i) (pairN (child1 a) i) (pairLeftLt ba.2.2)
    simp only [←atomsCourse] at h0 h1 h2
    simp only [ha,ite_false,h0,h1,h2]

theorem fullSupportModel (k a : M) :
    at2 fullSupportPR k a=O ↔ ∀ i,i<ₚ k→atomsM a i=O := by
  unfold fullSupportPR at2
  rw [eqIfModel,twoE,Equations.zero,constantModel]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ]
  change (if earlier atomMissingPR k a=Z then O else Z)=O ↔ _
  have missing (i : M) : at2 atomMissingPR i a=O ↔ atomsM a i≠O := by
    unfold atomMissingPR at2
    rw [eqIfModel,twoE,constantModel,Equations.zero]
    simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ]
    change (if atomsM a i=O then Z else O)=O ↔ _
    by_cases h : atomsM a i=O <;> simp [h,zeroNeOne]
  by_cases h : earlier atomMissingPR k a=Z
  · rw [ite_eq_left h]
    refine ⟨fun _ i hi=>?_,fun _=>rfl⟩
    apply Classical.byContradiction;intro he
    exact earlierSound _ _ _ h i hi ((missing i).mpr he)
  · rw [ite_eq_right h]
    refine ⟨fun e=>(Equations.nz _ e.symm).elim,fun p=>?_⟩
    apply False.elim
    apply h
    apply (earlierZeroIff _ _ _).mpr
    intro i hi he
    exact (missing i).mp he (p i hi)

#print axioms atomsLocalModel
#print axioms fullSupportModel
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH

