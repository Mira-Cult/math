import NumericBHModelArithmetic

/-! Actual source-model legality of the indexed BH notation. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk.OrderSemantic.ModelAddress
open Aperture.Bridge Aperture.Code Aperture.PRA
open FiniteTrace.PRCourse
open NativeLongAsk.FinitePlan.Numeric
variable {M : Type} [Ops M] [Model M]
local notation "Z" => (Z:M)
local notation "O" => (O:M)

theorem zeroNeOne : Z≠O := fun e=>Equations.nz Z e.symm

def priorM (t s j : M) := Packed.Rows.slot (P t ⊖ₚ j) s

theorem priorEval {k : Nat} (s t j : PR k) (xs : Fin k→M) :
    eval (lookupPrev s t j) xs=priorM (eval t xs) (eval s xs) (eval j xs) := by
  unfold lookupPrev priorM
  rw [headE,twoE,subE,oneE,predE,iterE]
  rfl

theorem priorEarlier (f : PR 2) (t j : M) (h : j<ₚ t) :
    priorM t (tableM f t) j=courseM f j := by
  unfold priorM
  have hn : t≠Z:=fun e=>noSuccZ _ (e ▸ h)
  have e : P t⊖ₚ j=t⊖ₚ S j := by rw [←pos hn,subSS,predS]
  rw [e,tableSlotM f t _ (Packed.Rows.reflectLt h),Packed.Rows.reflectTwice h]

theorem allConsModel {k : Nat} (a : PR k) (as : List (PR k)) (xs : Fin k→M) :
    eval (allPR (a::as)) xs=O ↔ eval a xs=O∧eval (allPR as) xs=O := by
  rw [show allPR (a::as)=andPR a (allPR as) from rfl,andPR,eqIfModel,numeralModel,Equations.zero]
  change (if eval a xs=O then eval (allPR as) xs else Z)=O ↔ _
  by_cases h:eval a xs=O
  · simp [h]
  · simp [h,zeroNeOne]

theorem allNilModel {k : Nat} (xs : Fin k→M) : eval (allPR ([] : List (PR k))) xs=O := by
  rw [allPR,numeralModel];rfl

theorem badPairModel (w i j : M) :
    at2 badArgumentPairPR j (pairN w i)=O ↔
      i<ₚ j∧lessM (Packed.Rows.slot i w) (Packed.Rows.slot j w)≠O := by
  unfold badArgumentPairPR at2
  simp only [ltModel,eqIfModel,twoE,tupleLookupModel,oneE,fE,gE,Equations.proj,constantModel,Equations.zero,
    Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,fstPair,sndPair]
  have e : Fin.cases j (push (pairN w i) Fin.elim0) 1=pairN w i := rfl
  rw [e,fstPair,sndPair]
  change (if j≤ₚ i then Z else if lessM (Packed.Rows.slot i w) (Packed.Rows.slot j w)=O then Z else O)=O ↔ _
  rcases Packed.leOrLt j i with h|h
  · change j≤ₚ i at h
    rw [ite_eq_left h]
    exact ⟨fun e=>(Equations.nz _ e.symm).elim,fun e=>(Packed.notLT _ (leTrans e.1 h)).elim⟩
  · change i<ₚ j at h
    have h':¬j≤ₚ i:=fun e=>Packed.notLT _ (leTrans h e)
    rw [ite_eq_right h']
    by_cases e:lessM (Packed.Rows.slot i w) (Packed.Rows.slot j w)=O
    · simp [e,zeroNeOne]
    · simp [e,h]

theorem badRowModel (w i : M) :
    at2 badArgumentRowPR i w=O ↔
      ∃ j,j<ₚ Packed.Rows.width w∧i<ₚ j∧lessM (Packed.Rows.slot i w) (Packed.Rows.slot j w)≠O := by
  unfold badArgumentRowPR at2 TraversalPosition.width
  simp only [twoE,oneE,pairE,Equations.proj]
  change earlier badArgumentPairPR (Packed.Rows.width w) (pairN w i)=O ↔ _
  rw [earlierOneIff]
  exact exists_congr (fun j=>and_congr_right (fun _=>badPairModel w i j))

theorem orderedArgsModel (w : M) :
    at1 orderedArgumentsPR w=O ↔
      ∀ i,i<ₚ Packed.Rows.width w→∀ j,j<ₚ Packed.Rows.width w→i<ₚ j→
        lessM (Packed.Rows.slot i w) (Packed.Rows.slot j w)=O := by
  unfold orderedArgumentsPR at1 TraversalPosition.width
  simp only [eqIfModel,twoE,oneE,Equations.proj,Equations.zero,constantModel]
  change (if earlier badArgumentRowPR (Packed.Rows.width w) w=Z then O else Z)=O ↔ _
  by_cases h:earlier badArgumentRowPR (Packed.Rows.width w) w=Z
  · rw [ite_eq_left h]
    refine ⟨fun _ i hi j hj hij=>?_ ,fun _=>rfl⟩
    apply Classical.byContradiction;intro hn
    exact earlierSound _ _ _ h i hi ((badRowModel w i).mpr ⟨j,hj,hij,hn⟩)
  · rw [ite_eq_right h]
    refine ⟨fun e=>(Equations.nz _ e.symm).elim,fun p=>?_⟩
    apply False.elim;apply h
    apply (earlierZeroIff _ _ _).mpr
    intro i hi he
    obtain ⟨j,hj,hij,hn⟩:=(badRowModel w i).mp he
    exact hn (p i hi j hj hij)

theorem badChildModel (w i a state : M) :
    at2 badLegalChildPR i (pairN w (pairN a state))=O ↔
      priorM a state (Packed.Rows.slot i w)≠O := by
  unfold badLegalChildPR at2
  simp only [eqIfModel,priorEval,tupleLookupEval,oneE,fE,gE,Equations.proj,constantModel,Equations.zero,
    Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,fstPair,sndPair]
  have e : Fin.cases i (push (pairN w (pairN a state)) Fin.elim0) 1=pairN w (pairN a state) := rfl
  rw [e,fstPair,sndPair,fstPair,sndPair]
  change (if priorM a state (Packed.Rows.slot i w)=O then Z else O)=O ↔ _
  by_cases h:priorM a state (Packed.Rows.slot i w)=O <;> simp [h,zeroNeOne]

theorem badChildrenModel (w a state : M) :
    earlier badLegalChildPR (Packed.Rows.width w) (pairN w (pairN a state))=Z ↔
      ∀ i,i<ₚ Packed.Rows.width w→priorM a state (Packed.Rows.slot i w)=O := by
  rw [earlierZeroIff]
  constructor
  · intro h i hi
    apply Classical.byContradiction
    intro e
    exact h i hi ((badChildModel w i a state).mpr e)
  · intro h i hi he
    exact (badChildModel w i a state).mp he (h i hi)

theorem nonzeroBitModel {n : Nat} (p : PR n) (xs : Fin n→M) :
    eval (nonzeroBit p) xs=O ↔ eval p xs≠Z := by
  unfold nonzeroBit
  rw [chooseModel,Equations.zero,numeralModel,show (lit 1:M)=O from rfl]
  by_cases h:eval p xs=Z <;> simp [h,zeroNeOne]

theorem legalStepModel (g n : Nat) (a state : M) :
    at2 (bhLegalStep g n) a state=O ↔
      a≠Z∧at1 (flatLabelPR g n) (labelM a)=O∧F (labelM a)=Packed.Rows.width (argsM a)∧
      (∀ i,i<ₚ Packed.Rows.width (argsM a)→∀ j,j<ₚ Packed.Rows.width (argsM a)→i<ₚ j→
        lessM (Packed.Rows.slot i (argsM a)) (Packed.Rows.slot j (argsM a))=O)∧
      ∀ i,i<ₚ Packed.Rows.width (argsM a)→priorM a state (Packed.Rows.slot i (argsM a))=O := by
  unfold bhLegalStep at2 TraversalPosition.width
  simp only [allConsModel,allNilModel,and_true,nonzeroBitModel,eqBitModel,labelEval,argsEval,oneE,fE,twoE,pairE,
    Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,Equations.zero]
  change a≠Z∧at1 (flatLabelPR g n) (labelM a)=O∧F (labelM a)=Packed.Rows.width (argsM a)∧
    at1 orderedArgumentsPR (argsM a)=O∧earlier badLegalChildPR (Packed.Rows.width (argsM a)) (pairN (argsM a) (pairN a state))=Z ↔ _
  rw [orderedArgsModel,badChildrenModel]

theorem legalLocalModel (g n : Nat) (a : M) :
    legalM g n a=O ↔
      a≠Z∧at1 (flatLabelPR g n) (labelM a)=O∧F (labelM a)=Packed.Rows.width (argsM a)∧
      (∀ i,i<ₚ Packed.Rows.width (argsM a)→∀ j,j<ₚ Packed.Rows.width (argsM a)→i<ₚ j→
        lessM (Packed.Rows.slot i (argsM a)) (Packed.Rows.slot j (argsM a))=O)∧
      ∀ i,i<ₚ Packed.Rows.width (argsM a)→legalM g n (Packed.Rows.slot i (argsM a))=O := by
  rw [legalCourse,courseEqM,legalStepModel]
  constructor
  · rintro ⟨ha,hb,hc,hd,he⟩
    refine ⟨ha,hb,hc,hd,?_⟩
    intro i hi
    rw [legalCourse,←priorEarlier _ _ _ (nodeSlotLt ha hi)]
    exact he i hi
  · rintro ⟨ha,hb,hc,hd,he⟩
    refine ⟨ha,hb,hc,hd,?_⟩
    intro i hi
    rw [priorEarlier _ _ _ (nodeSlotLt ha hi),←legalCourse]
    exact he i hi

#print axioms legalLocalModel
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH

