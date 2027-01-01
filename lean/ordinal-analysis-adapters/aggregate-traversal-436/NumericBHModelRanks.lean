import NumericBHModelLegal

/-! Compare the actual bounded cross-rank program in arbitrary PRA
models under pointwise equality of its child comparison operations.
All inductions have quantifier-free numerical matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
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

def eval3M (p : PR 3) (a b c : M) := eval p (push a (push b (push c Fin.elim0)))
def eval4M (p : PR 4) (a b c d : M) := eval p (push a (push b (push c (push d Fin.elim0))))

theorem threeCompModel {n : Nat} (p : PR 3) (a b c : PR n) (xs : Fin n→M) :
    eval (threeComp p a b c) xs=eval3M p (eval a xs) (eval b xs) (eval c xs) := by
  unfold threeComp eval3M
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>nomatch i) i) i) i <;> rfl

theorem fourCompModel {n : Nat} (p : PR 4) (a b c d : PR n) (xs : Fin n→M) :
    eval (PR.comp p (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0))))) xs=
      eval4M p (eval a xs) (eval b xs) (eval c xs) (eval d xs) := by
  unfold eval4M
  rw [Equations.comp]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>nomatch i) i) i) i) i <;> rfl

theorem eval4Term (p : PR 4) (w x c : M) : Aperture.PRA.Term (fun n=>eval4M p n w x c) := by
  unfold eval4M
  apply Aperture.PRA.Term.call
  intro i
  refine Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>Fin.cases ?_ (fun i=>nomatch i) i) i) i) i
  · exact .arg
  · exact .par w
  · exact .par x
  · exact .par c

def rankCountM (p : PR 3) (n w x c : M) := eval4M (rankCountPR p) n w x c

theorem rankCountZeroM (p : PR 3) (w x c : M) : rankCountM p Z w x c=Z := by
  unfold rankCountM eval4M rankCountPR
  rw [Equations.recZ,Equations.zero]

theorem rankCountSuccM (p : PR 3) (n w x c : M) :
    rankCountM p (S n) w x c =
      rankCountM p n w x c⊕ₚ (if eval3M p (Packed.Rows.slot n w) x c=O then O else Z) := by
  unfold rankCountM eval4M rankCountPR
  rw [Equations.recS,addE,eqIfModel,threeCompModel,tupleLookupEval]
  simp only [constantModel,Equations.zero,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ]
  rfl

theorem rankCountCongr (p q : PR 3) (n w x c d : M)
    (h : ∀ i,i<ₚ n→eval3M p (Packed.Rows.slot i w) x c=eval3M q (Packed.Rows.slot i w) x d) :
    rankCountM p n w x c=rankCountM q n w x d := by
  refine Model.induction (fun i=>i≤ₚ n→rankCountM p i w x c=rankCountM q i w x d)
    (by unfold rankCountM LEq; pra_matrix <;> exact eval4Term (M:=M) _ _ _ _) ?_ ?_ n (leR _)
  · intro _;rw [rankCountZeroM,rankCountZeroM]
  · intro j ih hj
    rw [rankCountSuccM,rankCountSuccM,ih (leTrans (leStep _) hj),h j hj]

def crossRanksM (p : PR 3) (n w z c : M) := eval4M (crossRankPR p) n w z c

theorem crossRanksZeroM (p : PR 3) (w z c : M) : crossRanksM p Z w z c=Z := by
  unfold crossRanksM eval4M crossRankPR
  rw [Equations.recZ,Equations.zero]

theorem crossRanksStepM (p : PR 3) (n w z c : M) :
    crossRanksM p (S n) w z c =
      consN ((Packed.Rows.width w⊖ₚ S n)⊕ₚ rankCountM p (Packed.Rows.width z) z
        (Packed.Rows.slot (Packed.Rows.width w⊖ₚ S n) w) c) (crossRanksM p n w z c) := by
  unfold crossRanksM eval4M crossRankPR
  rw [Equations.recS]
  unfold crossRankStep TraversalPosition.width
  simp only [incE,pairE,addE,fourCompModel,tupleLookupEval,subE,oneE,Equations.proj,
    Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ]
  rfl

theorem crossRanksCongr (p q : PR 3) (w z c d : M)
    (h : ∀ i,i<ₚ Packed.Rows.width z→∀ j,j<ₚ Packed.Rows.width w→
      eval3M p (Packed.Rows.slot i z) (Packed.Rows.slot j w) c=
      eval3M q (Packed.Rows.slot i z) (Packed.Rows.slot j w) d) :
    crossRanksM p (Packed.Rows.width w) w z c=crossRanksM q (Packed.Rows.width w) w z d := by
  refine Model.induction (fun n=>n≤ₚ Packed.Rows.width w→crossRanksM p n w z c=crossRanksM q n w z d)
    (by unfold crossRanksM LEq Packed.Rows.width;pra_matrix <;> exact eval4Term (M:=M) _ _ _ _) ?_ ?_ _ (leR _)
  · intro _;rw [crossRanksZeroM,crossRanksZeroM]
  · intro j ih hj
    rw [crossRanksStepM,crossRanksStepM,ih (leTrans (leStep _) hj)]
    rw [rankCountCongr _ _ _ _ _ _ _ (fun i hi=>h i hi _ (Packed.Rows.reflectLt hj))]

theorem bhPreviousModel (a b t state : M) :
    eval3M bhPreviousPR a b (pairN t state)=priorM t state (pairN a b) := by
  unfold eval3M bhPreviousPR
  rw [priorEval]
  simp only [oneE,fE,gE,pairE,Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,fstPair,sndPair]
  change priorM (F (pairN t state)) (G (pairN t state)) (pairN a b)=_
  rw [fstPair,sndPair]

def actualLessPR3 : PR 3 := two bhComparePR (.proj 0) (.proj 1)
theorem actualLessModel (a b c : M) : eval3M actualLessPR3 a b c=lessM a b := by
  unfold eval3M actualLessPR3 lessM
  rw [twoE,Equations.proj,Equations.proj]
  rfl

theorem earlierPairModel {t a b : M} (h : pairN a b<ₚ t) :
    eval3M bhPreviousPR a b (pairN t (tableM bhCompareStep t))=lessM a b := by
  rw [bhPreviousModel,priorEarlier _ _ _ h,lessCourse]

#print axioms rankCountCongr
#print axioms crossRanksCongr
#print axioms earlierPairModel
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH

