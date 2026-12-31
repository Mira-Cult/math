import PRAL2BridgeMathlib436.LiteralProofModel
import PRAL2Bridge.PredicateCaseTransfer

/-! Literal proof-branch extraction from arbitrary-model numerical laws.
All source formulas are translated by the existing proof-preserving
PRA-to-L2 interpretation. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal
open Aperture.Bridge Aperture.Code

def bodyAccepted : PR 2 := nonzeroPR proofLiteral
def bodyTag (i : Nat) : PR 2 := isEqPR (one first (.proj 1)) (constant i)
def bodyArg (i : Nat) : PR 2 := listArgPR i (one second (.proj 1))
def bodyChild (i : Nat) : PR 2 := two proofLiteral (.proj 0) (bodyArg i)
def bodyChildAccepted (i : Nat) : PR 2 := nonzeroPR (bodyChild i)
def bodyChildEarlier (i : Nat) : PR 2 := ltIf (bodyArg i) (.proj 1) (constant 1) .zero
def bodyConclusion : PR 2 := tl proofLiteral
def childConclusion (i : Nat) : PR 2 := tl (bodyChild i)
def bodyArgValid (i : Nat) : PR 2 := nonzeroPR (formHeightPR (bodyArg i))
def mpLeftFormula : PR 2 := tagPair 3 (bodyArg 0) (bodyArg 1)
def mpLeftMatches : PR 2 := isEqPR (childConclusion 2) mpLeftFormula
def mpRightMatches : PR 2 := isEqPR (childConclusion 3) (bodyArg 0)
def mpConclusionMatches : PR 2 := isEqPR bodyConclusion (bodyArg 1)

def genChildMatches : PR 2 := isEqPR (childConclusion 2) (bodyArg 1)
def genConclusionMatches (t : Nat) : PR 2 := isEqPR bodyConclusion (tagPair (t+2) (bodyArg 0) (bodyArg 1))
def extraConclusionMatches : PR 2 := isEqPR bodyConclusion (.proj 0)
def extraFormulaValid : PR 2 := nonzeroPR (formHeightPR (.proj 0))

namespace ModelArithmetic
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

omit [Ops M] [Model M] in
theorem pushTwo (xs : Fin 2→M) : push (xs 0) (push (xs 1) Fin.elim0)=xs := by
  funext i
  refine Fin.cases rfl (fun j=>Fin.cases rfl (fun l=>Fin.elim0 l) j) i

theorem bodyAcceptedM (xs : Fin 2→M) : eval bodyAccepted xs=if proofRawM (xs 0) (xs 1)=Z then Z else O := by
  rw [bodyAccepted,nonzeroPRModel]
  unfold proofRawM at2
  rw [pushTwo];rfl

theorem bodyTagM (i : Nat) (xs : Fin 2→M) : eval (bodyTag i) xs=if F (xs 1)=lit i then O else Z := by
  rw [bodyTag,isEqPRModel,oneE,Equations.proj,constE];rfl

theorem bodyArgM (i : Nat) (xs : Fin 2→M) : eval (bodyArg i) xs=slot (lit i) (G (xs 1)) := by
  rw [bodyArg,listArgM,oneE,Equations.proj];rfl

theorem bodyChildM (i : Nat) (xs : Fin 2→M) :
    eval (bodyChild i) xs=proofRawM (xs 0) (slot (lit i) (G (xs 1))) := by
  rw [bodyChild,twoE,Equations.proj,bodyArgM];rfl

theorem bodyConclusionM (xs : Fin 2→M) :
    eval bodyConclusion xs=tail (proofRawM (xs 0) (xs 1)) := by
  rw [bodyConclusion,tailE]
  unfold proofRawM at2
  rw [pushTwo]

theorem mpFactsM (xs : Fin 2→M) (ha:eval bodyAccepted xs=O) (ht:eval (bodyTag 2) xs=O) :
    let e:=xs 0
    let n:=xs 1
    let p:=slot (lit 0) (G n)
    let q:=slot (lit 1) (G n)
    let a:=proofRawM e (slot (lit 2) (G n))
    let b:=proofRawM e (slot (lit 3) (G n))
    a≠Z ∧ b≠Z ∧ tail a=codeTwoM 3 p q ∧ tail b=p ∧ formHeightM p≠Z ∧ formHeightM q≠Z ∧ tail (proofRawM e n)=q := by
  have h0 : proofRawM (xs 0) (xs 1)≠Z := by
    rw [bodyAcceptedM] at ha
    intro eq
    rw [eq] at ha
    simp only [ite_true] at ha
    exact Equations.nz Z ha.symm
  have h2:F (xs 1)=lit 2 := by
    rw [bodyTagM] at ht
    by_contra no
    simp [no] at ht
    exact Equations.nz Z ht.symm
  have eq:=proofRawMP (xs 0) (xs 1) h2
  dsimp only at eq ⊢
  rw [eq] at h0
  split at h0
  · rename_i h
    refine ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,?_⟩
    rw [eq]
    split
    · exact proofInfoTail _ _
    · rename_i hn;exact False.elim (hn h)
  · exact False.elim (h0 rfl)

theorem acceptedMPChildren (xs : Fin 2→M) (ha:eval bodyAccepted xs=O) (ht:eval (bodyTag 2) xs=O) :
    eval (bodyChildAccepted 2) xs=O ∧ eval (bodyChildAccepted 3) xs=O := by
  have f:=mpFactsM xs ha ht
  dsimp only at f
  rw [bodyChildAccepted,nonzeroPRModel,bodyChildM,bodyChildAccepted,nonzeroPRModel,bodyChildM]
  simp [f.1,f.2.1,O]

theorem acceptedMPFormulas (xs : Fin 2→M) (ha:eval bodyAccepted xs=O) (ht:eval (bodyTag 2) xs=O) :
    eval (bodyArgValid 0) xs=O ∧ eval (bodyArgValid 1) xs=O ∧
      eval mpLeftMatches xs=O ∧ eval mpRightMatches xs=O ∧ eval mpConclusionMatches xs=O := by
  have f:=mpFactsM xs ha ht
  dsimp only at f
  simp only [bodyArgValid,nonzeroPRModel,formHeightPRModel,bodyArgM,mpLeftMatches,mpRightMatches,mpConclusionMatches,
    isEqPRModel,childConclusion,tailE,bodyChildM,mpLeftFormula,tagPairModel,bodyConclusionM]
  simp [f.2.2.2.2.1,f.2.2.2.2.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.2.2,O]

theorem acceptedProofChildEarlier (i t : Nat) (hn:t≠0) (xs : Fin 2→M) (ht:eval (bodyTag t) xs=O) :
    eval (bodyChildEarlier i) xs=O := by
  have hy:F (xs 1)=lit t:=by
    rw [bodyTagM] at ht
    by_contra no
    simp [no] at ht
    exact Equations.nz Z ht.symm
  have hb:F (xs 1)≠Z:=fun h=>hn (litInjective t 0 (hy.symm.trans h))
  have hlt : G (xs 1)<ₚxs 1:=by
    conv_rhs => rw [←decodePair (xs 1)]
    exact pairRightStrict _ _ hb
  have h : eval (bodyArg i) xs<ₚeval (.proj 1 : PR 2) xs:=by
    rw [bodyArgM,Equations.proj]
    exact leTrans (leSucc (slotLe i _)) hlt
  rw [bodyChildEarlier,ltIfYes _ _ _ _ _ h,constE];rfl


theorem proofBodyAcceptedNonzero (xs : Fin 2→M) (ha:eval bodyAccepted xs=O) :
    proofRawM (xs 0) (xs 1)≠Z := by
  rw [bodyAcceptedM] at ha
  intro eq
  rw [eq] at ha
  simp only [ite_true] at ha
  exact Equations.nz Z ha.symm

theorem proofBodyTagEq (t : Nat) (xs : Fin 2→M) (ht:eval (bodyTag t) xs=O) :
    F (xs 1)=lit t := by
  rw [bodyTagM] at ht
  by_contra no
  simp [no] at ht
  exact Equations.nz Z ht.symm

theorem acceptedGenFacts (t : Nat) (h:t=3∨t=4) (xs : Fin 2→M) (ha:eval bodyAccepted xs=O) (ht:eval (bodyTag t) xs=O) :
    eval (bodyChildAccepted 2) xs=O ∧ eval (bodyArgValid 1) xs=O ∧
      eval genChildMatches xs=O ∧ eval (genConclusionMatches t) xs=O := by
  have hn:=proofBodyAcceptedNonzero xs ha
  have eq:=proofRawGen (xs 0) (xs 1) t h (proofBodyTagEq t xs ht)
  dsimp only at eq
  rw [eq] at hn
  split at hn
  · rename_i h
    simp only [bodyChildAccepted,nonzeroPRModel,bodyChildM,bodyArgValid,formHeightPRModel,bodyArgM,
      genChildMatches,genConclusionMatches,isEqPRModel,childConclusion,tailE,tagPairModel,bodyConclusionM]
    have out:tail (proofRawM (xs 0) (xs 1))=codeTwoM (t+2) (slot (lit 0) (G (xs 1))) (slot (lit 1) (G (xs 1))) := by
      rw [eq]
      split
      · exact proofInfoTail _ _
      · rename_i no;exact False.elim (no h)
    simp [h.2.1,h.2.2.1,h.2.2.2,out,O]
  · exact False.elim (hn rfl)

theorem acceptedExtraFacts (xs : Fin 2→M) (ha:eval bodyAccepted xs=O) (ht:eval (bodyTag 1) xs=O) :
    eval extraConclusionMatches xs=O ∧ eval extraFormulaValid xs=O := by
  have hn:=proofBodyAcceptedNonzero xs ha
  have eq:=proofRawExtra (xs 0) (xs 1) (proofBodyTagEq 1 xs ht)
  rw [eq] at hn
  split at hn
  · rename_i h
    have out:tail (proofRawM (xs 0) (xs 1))=xs 0:=by
      rw [eq]
      split
      · rw [proofInfoTail,←h.1]
      · rename_i no;exact False.elim (no h)
    simp only [extraConclusionMatches,extraFormulaValid,isEqPRModel,nonzeroPRModel,formHeightPRModel,
      Equations.proj,bodyConclusionM,out,ite_true]
    simp [h.1,h.2,O]
  · exact False.elim (hn rfl)

theorem proofTagCases (xs : Fin 2→M) (ha:eval bodyAccepted xs=O) :
    ∃ t:Nat,t<5 ∧ eval (bodyTag t) xs=O := by
  by_contra no
  have h : ∀ t<5,F (xs 1)≠lit t := by
    intro t ht e
    apply no
    refine ⟨t,ht,?_⟩
    rw [bodyTagM,e]
    simp
  have eq:=proofRawBad (xs 0) (xs 1) h
  rw [bodyAcceptedM,eq] at ha
  simp only [ite_true] at ha
  exact Equations.nz Z ha.symm

theorem proofTagFinite (xs : Fin 2→M) (ha:eval bodyAccepted xs=O) :
    ∃ f∈[bodyTag 0,bodyTag 1,bodyTag 2,bodyTag 3,bodyTag 4],eval f xs=O := by
  obtain ⟨i,hi,h⟩:=proofTagCases xs ha
  have cases : i=0∨i=1∨i=2∨i=3∨i=4:=by omega
  refine ⟨bodyTag i,?_,h⟩
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp

end ModelArithmetic

namespace L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
variable {T : L2.Form→Prop} {Γ : List L2.Form}

structure MPFacts (ts : Fin 2→Term) : Prop where
  leftAccepted : D T Γ (graph (bodyChildAccepted 2) ts (.num 1))
  rightAccepted : D T Γ (graph (bodyChildAccepted 3) ts (.num 1))
  leftEarlier : D T Γ (graph (bodyChildEarlier 2) ts (.num 1))
  rightEarlier : D T Γ (graph (bodyChildEarlier 3) ts (.num 1))
  antecedentValid : D T Γ (graph (bodyArgValid 0) ts (.num 1))
  conclusionValid : D T Γ (graph (bodyArgValid 1) ts (.num 1))
  leftMatches : D T Γ (graph mpLeftMatches ts (.num 1))
  rightMatches : D T Γ (graph mpRightMatches ts (.num 1))
  conclusionMatches : D T Γ (graph mpConclusionMatches ts (.num 1))

theorem mpFacts (ts : Fin 2→Term) (ha : D T Γ (graph bodyAccepted ts (.num 1)))
    (ht : D T Γ (graph (bodyTag 2) ts (.num 1))) : MPFacts (T:=T) (Γ:=Γ) ts := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedMPChildren xs a b).1) ts ha ht
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedMPChildren xs a b).2) ts ha ht
  · exact graphFromModelPredicateImp _ _ (fun _ _ _ xs b=>ModelArithmetic.acceptedProofChildEarlier 2 2 (by decide) xs b) ts ht
  · exact graphFromModelPredicateImp _ _ (fun _ _ _ xs b=>ModelArithmetic.acceptedProofChildEarlier 3 2 (by decide) xs b) ts ht
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedMPFormulas xs a b).1) ts ha ht
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedMPFormulas xs a b).2.1) ts ha ht
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedMPFormulas xs a b).2.2.1) ts ha ht
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedMPFormulas xs a b).2.2.2.1) ts ha ht
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedMPFormulas xs a b).2.2.2.2) ts ha ht

structure GenFacts (t : Nat) (ts : Fin 2→Term) : Prop where
  childAccepted : D T Γ (graph (bodyChildAccepted 2) ts (.num 1))
  childEarlier : D T Γ (graph (bodyChildEarlier 2) ts (.num 1))
  formulaValid : D T Γ (graph (bodyArgValid 1) ts (.num 1))
  childMatches : D T Γ (graph genChildMatches ts (.num 1))
  conclusionMatches : D T Γ (graph (genConclusionMatches t) ts (.num 1))

theorem genFacts (t : Nat) (h:t=3∨t=4) (ts : Fin 2→Term) (ha : D T Γ (graph bodyAccepted ts (.num 1)))
    (ht : D T Γ (graph (bodyTag t) ts (.num 1))) : GenFacts (T:=T) (Γ:=Γ) t ts := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedGenFacts t h xs a b).1) ts ha ht
  · exact graphFromModelPredicateImp _ _ (fun _ _ _ xs b=>ModelArithmetic.acceptedProofChildEarlier 2 t (by omega) xs b) ts ht
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedGenFacts t h xs a b).2.1) ts ha ht
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedGenFacts t h xs a b).2.2.1) ts ha ht
  · exact graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedGenFacts t h xs a b).2.2.2) ts ha ht

theorem extraFacts (ts : Fin 2→Term) (ha : D T Γ (graph bodyAccepted ts (.num 1)))
    (ht : D T Γ (graph (bodyTag 1) ts (.num 1))) :
    D T Γ (graph extraConclusionMatches ts (.num 1)) ∧ D T Γ (graph extraFormulaValid ts (.num 1)) := by
  exact ⟨graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedExtraFacts xs a b).1) ts ha ht,
    graphFromModelPredicateImp2 _ _ _ (fun _ _ _ xs a b=>(ModelArithmetic.acceptedExtraFacts xs a b).2) ts ha ht⟩

#print axioms genFacts
#print axioms extraFacts

theorem bodyCaseSplit (ts : Fin 2→Term) (ha:D T Γ (graph bodyAccepted ts (.num 1))) (goal : L2.Form)
    (branches : ∀ t<5,D T (Γ++[graph (bodyTag t) ts (.num 1)]) goal) : D T Γ goal := by
  apply graphFiniteCaseSplit bodyAccepted [bodyTag 0,bodyTag 1,bodyTag 2,bodyTag 3,bodyTag 4]
    (fun _ _ _ xs h=>ModelArithmetic.proofTagFinite xs h) ts ha goal
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;> apply branches <;> decide

#print axioms bodyCaseSplit

#print axioms mpFacts
end L2Transfer
end L2Logic.CodedOmega.Literal
