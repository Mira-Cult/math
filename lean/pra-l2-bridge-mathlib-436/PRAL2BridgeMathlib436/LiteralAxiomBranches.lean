import PRAL2BridgeMathlib436.LiteralProofTruthStep

/-! Exact axiom-schema dispatch and literal object readback of its guards. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal
open Aperture.Bridge Aperture.Code

def axInput : PR 2 := one second (one second (.proj 1))
def axTag (i : Nat) : PR 2 := isEqPR (one first (one second (.proj 1))) (constant i)
def axArg (i : Nat) : PR 2 := listArgPR i axInput
def axChecked : PR 2 := andPR bodyAccepted (bodyTag 0)
def axInputGuard (p : PR 1) : PR 2 := nonzeroPR (one p axInput)
def axConclusionMatches (p : PR 1) : PR 2 := isEqPR bodyConclusion (one p axInput)

namespace ModelArithmetic
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem axInputModel (xs : Fin 2→M) : eval axInput xs=G (G (xs 1)) := by
  rw [axInput,oneE,oneE,Equations.proj];rfl
theorem axTagModel (i : Nat) (xs : Fin 2→M) : eval (axTag i) xs=if F (G (xs 1))=lit i then O else Z := by
  rw [axTag,isEqPRModel,oneE,oneE,Equations.proj,constE];rfl
theorem axCheckedModel (xs : Fin 2→M) (h:eval axChecked xs=O) : eval bodyAccepted xs=O ∧ eval (bodyTag 0) xs=O := by
  rw [axChecked,andPRModel,bodyAcceptedM] at h
  rw [bodyAcceptedM]
  by_cases hz:proofRawM (xs 0) (xs 1)=Z
  · simp [hz] at h
    exact False.elim (Equations.nz Z h.symm)
  · have nz : (O:M)≠Z:=Equations.nz _
    simp [hz,nz] at h
    exact ⟨by simp [hz],h⟩

theorem axAcceptedModel (xs : Fin 2→M) (h:eval axChecked xs=O) :
    at1 axLiteral (G (xs 1))≠Z ∧ tail (proofRawM (xs 0) (xs 1))=tail (at1 axLiteral (G (xs 1))) := by
  obtain ⟨ha,ht⟩:=axCheckedModel xs h
  have hn:=proofBodyAcceptedNonzero xs ha
  have eq:=proofRawAx (xs 0) (xs 1) (proofBodyTagEq 0 xs ht)
  have nz : at1 axLiteral (G (xs 1))≠Z := by
    intro e
    rw [eq,e] at hn
    exact hn (by simp)
  refine ⟨nz,?_⟩
  rw [eq]
  simp [nz,proofInfoTail]

theorem axTagFinite (xs : Fin 2→M) (h:eval axChecked xs=O) :
    ∃ i:Nat,i<literalRows.length ∧ eval (axTag i) xs=O := by
  obtain ⟨j,hj,_⟩:=axLiteralModel (G (xs 1)) (axAcceptedModel xs h).1
  refine ⟨j.val,j.isLt,?_⟩
  rw [axTagModel,hj];simp

theorem axRowSelected (i : Fin literalRows.length) (xs : Fin 2→M) (h:eval axChecked xs=O) (ht:eval (axTag i.val) xs=O) :
    at1 literalRows[i] (eval axInput xs)≠Z ∧
      tail (proofRawM (xs 0) (xs 1))=tail (at1 literalRows[i] (eval axInput xs)) := by
  obtain ⟨ha,he⟩:=axAcceptedModel xs h
  obtain ⟨j,hj,ej⟩:=axLiteralModel (G (xs 1)) ha
  have ti : F (G (xs 1))=lit i.val:=by
    rw [axTagModel] at ht
    by_contra no
    simp [no] at ht
    exact Equations.nz Z ht.symm
  have ij : i=j:=Fin.ext (litInjective i.val j.val (ti.symm.trans hj))
  rw [←ij] at ej
  rw [ej] at ha he
  rw [axInputModel]
  exact ⟨ha,he⟩

theorem axRowGuardFacts (i : Fin literalRows.length) (arity : Nat) (hs : List (PR 1)) (guard result : PR 1)
    (row : literalRows[i]=rowPR arity hs guard result) (xs : Fin 2→M) (h:eval axChecked xs=O) (ht:eval (axTag i.val) xs=O) :
    (∀ p∈hs,eval (axInputGuard p) xs=O) ∧ eval (axInputGuard guard) xs=O ∧ eval (axConclusionMatches result) xs=O := by
  obtain ⟨ha,he⟩:=axRowSelected i xs h ht
  rw [row] at ha he
  obtain ⟨_,hsok,gok,res⟩:=rowGuardModel arity hs guard result (eval axInput xs) ha
  have a (p : PR 1) (h:at1 p (eval axInput xs)≠Z):eval (axInputGuard p) xs=O:=by
    rw [axInputGuard,nonzeroPRModel,oneE]
    simp [h,O]
  refine ⟨fun p hp=>a p (hsok p hp),a guard gok,?_⟩
  rw [axConclusionMatches,isEqPRModel,bodyConclusionM,oneE,he,res]
  simp [O]
end ModelArithmetic

namespace L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem axCheckedIntro (ts : Fin 2→Term) (h:D T Γ (graph bodyAccepted ts (.num 1))) (t:D T Γ (graph (bodyTag 0) ts (.num 1))) :
    D T Γ (graph axChecked ts (.num 1)) := by
  apply graphFromModelPredicateImp2 _ _ _ ?_ ts h t
  intro M _ _ xs ha ht
  rw [axChecked,ModelArithmetic.andPRModel,ha,ht]
  have nz : Aperture.PRA.O≠(Aperture.PRA.Z:M):=Aperture.PRA.Equations.nz _
  simp [nz]

structure RowFacts (ts : Fin 2→Term) (hs : List (PR 1)) (guard result : PR 1) : Prop where
  heights : ∀ p∈hs,D T Γ (graph (axInputGuard p) ts (.num 1))
  guardValid : D T Γ (graph (axInputGuard guard) ts (.num 1))
  conclusionMatches : D T Γ (graph (axConclusionMatches result) ts (.num 1))

theorem axRowFacts (i : Fin literalRows.length) (arity : Nat) (hs : List (PR 1)) (guard result : PR 1)
    (row : literalRows[i]=rowPR arity hs guard result) (ts : Fin 2→Term)
    (h:D T Γ (graph axChecked ts (.num 1))) (t:D T Γ (graph (axTag i.val) ts (.num 1))) :
    RowFacts (T:=T) (Γ:=Γ) ts hs guard result := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.axRowGuardFacts i arity hs guard result row xs a b).1 p hp) ts h t
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.axRowGuardFacts i arity hs guard result row xs a b).2.1) ts h t
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.axRowGuardFacts i arity hs guard result row xs a b).2.2) ts h t

theorem axCaseSplit (ts : Fin 2→Term) (h:D T Γ (graph axChecked ts (.num 1))) (goal:L2.Form)
    (branches : ∀ i<literalRows.length,D T (Γ++[graph (axTag i) ts (.num 1)]) goal) : D T Γ goal := by
  let ps := (List.range literalRows.length).map axTag
  refine graphFiniteCaseSplit axChecked ps ?_ ts h goal ?_
  · intro M _ _ xs a
    obtain ⟨i,hi,h⟩:=ModelArithmetic.axTagFinite xs a
    exact ⟨axTag i,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,h⟩
  · intro f hf
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hf
    exact branches i (List.mem_range.mp hi)

#print axioms axRowFacts
#print axioms axCaseSplit
end L2Transfer
end L2Logic.CodedOmega.Literal
