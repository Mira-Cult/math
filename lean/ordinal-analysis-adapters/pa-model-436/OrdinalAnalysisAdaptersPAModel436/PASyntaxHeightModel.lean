import OrdinalAnalysisAdaptersPAModel436.PACheckerLeafModel
import PRALogic.ModelAutomation.ParametricRow

/-! Actual syntax height constructor equations in arbitrary literal PRA
models. The inputs are numeric codes, not meta-level finite expressions. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck.Model (mmax vec maxModel)
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local simp] oneE twoE fE gE fstPair sndPair constE Equations.proj Equations.zero chooseE incE condZ

@[local simp] theorem litEq (a b : Nat) : ((lit a:M)=lit b) ↔ a=b := ⟨litInjective _ _,fun h=>congrArg lit h⟩
@[local simp] theorem litZero (a : Nat) : ((lit a:M)=Z) ↔ a=0 := litEq a 0

export Aperture.PRA.Packed.Course.ParamRow (rightStrict)

private def row (p : PR 2) (i : M) := vec i (at1 (tablePR p) i)
private theorem priorModel (p : PR 2) (i : M) (a : PR 2)
    (ha : Aperture.PRA.eval a (row p i)<ₚ i) :
    Aperture.PRA.eval (lookupPrev (.proj 1) (.proj 0) a) (row p i) = at1 (coursePR p) (Aperture.PRA.eval a (row p i)) :=
  lookupValue _ _ _ _ p (by unfold row vec; simp only [Equations.proj]; rfl) (by rw [Equations.proj]; exact ha)

private def unH {k : Nat} (a : PR k) := chooseZero a .zero (inc a)
private def biH {k : Nat} (a b : PR k) := chooseZero a .zero (chooseZero b .zero (inc (ltIf a b b a)))
noncomputable def uHM (a : M) : M := if a=Z then Z else S a
noncomputable def bHM (a b : M) : M := if a=Z then Z else if b=Z then Z else S (mmax a b)
@[local simp] theorem unHModel {k : Nat} (a : PR k) (v : Fin k→M) : Aperture.PRA.eval (unH a) v=uHM (Aperture.PRA.eval a v) := by
  unfold unH uHM
  rw [chooseE,Equations.zero,incE]
  split <;> rename_i h
  · rw [h,condZ]
  · rw [condNZ h]
@[local simp] theorem biHModel {k : Nat} (a b : PR k) (v : Fin k→M) : Aperture.PRA.eval (biH a b) v=bHM (Aperture.PRA.eval a v) (Aperture.PRA.eval b v) := by
  unfold biH bHM
  simp only [chooseE,Equations.zero,incE]
  change cond (Aperture.PRA.eval a v) Z (cond (Aperture.PRA.eval b v) Z (S (Aperture.PRA.eval (PALogic.Spec.PA.Certificate.NumericalCheck.maxPR a b) v))) = _
  rw [maxModel]
  split <;> rename_i h
  · rw [h,condZ]
  · rw [condNZ h]
    split <;> rename_i h'
    · rw [h',condZ]
    · rw [condNZ h']

private def K := one first (PR.proj (0 : Fin 2))
private def A := one second (PR.proj (0 : Fin 2))
private def L := one first A
private def R := one second A
private def Look (a : PR 2) := lookupPrev (.proj 1) (.proj 0) a

@[local simp] theorem rowK (p : PR 2) (k a : M) : Aperture.PRA.eval K (row p (pairN k a))=k := by
  simp only [K,oneE,Equations.proj,fE];change F (pairN k a)=k;rw [fstPair]
@[local simp] theorem rowA (p : PR 2) (k a : M) : Aperture.PRA.eval A (row p (pairN k a))=a := by
  simp only [A,oneE,Equations.proj,gE];change G (pairN k a)=a;rw [sndPair]
@[local simp] theorem rowL (p : PR 2) (k a b : M) : Aperture.PRA.eval L (row p (pairN k (pairN a b)))=a := by simp [L]
@[local simp] theorem rowR (p : PR 2) (k a b : M) : Aperture.PRA.eval R (row p (pairN k (pairN a b)))=b := by simp [R]

private theorem lookA (p : PR 2) (k a : M) (hk : k≠Z) :
    Aperture.PRA.eval (Look A) (row p (pairN k a))=at1 (coursePR p) a := by
  rw [Look,priorModel,rowA]
  rw [rowA];exact rightStrict _ _ hk
private theorem lookL (p : PR 2) (k a b : M) (hk : k≠Z) :
    Aperture.PRA.eval (Look L) (row p (pairN k (pairN a b)))=at1 (coursePR p) a := by
  rw [Look,priorModel,rowL]
  rw [rowL];exact leTrans (leSucc (fstSmall _ _)) (rightStrict _ _ hk)
private theorem lookR (p : PR 2) (k a b : M) (hk : k≠Z) :
    Aperture.PRA.eval (Look R) (row p (pairN k (pairN a b)))=at1 (coursePR p) b := by
  rw [Look,priorModel,rowR]
  rw [rowR];exact leTrans (leSucc (sndSmall _ _)) (rightStrict _ _ hk)

private def termStep := chooseZero K (constant 1)
    (eqIf K (constant 1) (chooseZero A (constant 1) .zero)
      (eqIf K (constant 2) (unH (Look A))
        (eqIf K (constant 3) (biH (Look L) (Look R))
          (eqIf K (constant 4) (biH (Look L) (Look R)) .zero))))
private theorem termStepExact : termStep=termHeightStep := rfl
private def formStep := let atoms := biH (one termHeightPR L) (one termHeightPR R)
  chooseZero K atoms
    (eqIf K (constant 1) atoms
      (eqIf K (constant 3) (biH (Look L) (Look R))
        (eqIf K (constant 4) (unH (Look A))
          (eqIf K (constant 5) (unH (Look R)) .zero))))
private theorem formStepExact : formStep=formHeightStep := rfl

@[local simp] theorem litNonzero (k : Nat) (hk : k≠0) : (lit k:M)≠Z := fun h=>hk ((litZero _).mp h)

private theorem termEvalStep (i : M) : at1 termHeightPR i=Aperture.PRA.eval termStep (row termHeightStep i) := by
  rw [termHeightPR,courseExact,termStepExact];rfl
private theorem formEvalStep (i : M) : at1 formHeightPR i=Aperture.PRA.eval formStep (row formHeightStep i) := by
  rw [formHeightPR,courseExact,formStepExact];rfl

theorem termVar (x : M) : at1 termHeightPR (pairN Z x)=S Z := by
  rw [termEvalStep]
  unfold termStep
  rw [chooseE,rowK,condZ,constE];rfl

theorem termZero : at1 termHeightPR (pairN (S Z) (Z:M))=S Z := by
  rw [termEvalStep]
  unfold termStep
  change Aperture.PRA.eval _ (row termHeightStep (pairN (lit 1) Z))=S Z
  rw [chooseE,rowK,condNZ (litNonzero 1 (by decide)),eqIfSame,chooseE,rowA,condZ,constE]
  · rfl
  · rw [rowK,constE]

theorem termSucc (a : M) : at1 termHeightPR (pairN (lit 2) a)=uHM (at1 termHeightPR a) := by
  rw [termEvalStep];unfold termStep
  rw [chooseE,rowK,condNZ (litNonzero 2 (by decide)),eqIfE',rowK,constE]
  simp only [litEq,show ¬(2:Nat)=1 by decide,ite_false,eqIfE',rowK,constE,unHModel]
  rw [lookA _ _ _ (litNonzero 2 (by decide))]
  rfl

theorem termBinary (a b : M) (k : Nat) (hk : k=3 ∨ k=4) : at1 termHeightPR (pairN (lit k) (pairN a b))=bHM (at1 termHeightPR a) (at1 termHeightPR b) := by
  rcases hk with rfl|rfl <;> rw [termEvalStep] <;> unfold termStep <;>
    rw [chooseE,rowK,condNZ (litNonzero _ (by decide)),eqIfE',rowK,constE] <;>
    simp only [litEq,eqIfE',rowK,constE,show ¬(3:Nat)=1 by decide,show ¬(3:Nat)=2 by decide,show ¬(4:Nat)=1 by decide,show ¬(4:Nat)=2 by decide,show ¬(4:Nat)=3 by decide,ite_false,ite_true,biHModel] <;> rw [lookL _ _ _ _ (litNonzero _ (by decide)),lookR _ _ _ _ (litNonzero _ (by decide))]
  all_goals rfl

theorem formAtom (a b : M) (k : Nat) (hk : k=0 ∨ k=1) : at1 formHeightPR (pairN (lit k) (pairN a b))=bHM (at1 termHeightPR a) (at1 termHeightPR b) := by
  rcases hk with rfl|rfl <;> rw [formEvalStep] <;> unfold formStep <;> rw [chooseE,rowK]
  · rw [show (lit 0:M)=Z from rfl,condZ,biHModel,oneE,oneE,rowL,rowR]
  · rw [condNZ (litNonzero 1 (by decide)),eqIfSame,biHModel,oneE,oneE,rowL,rowR]
    rw [rowK,constE]

theorem formImp (a b : M) : at1 formHeightPR (pairN (lit 3) (pairN a b))=bHM (at1 formHeightPR a) (at1 formHeightPR b) := by
  rw [formEvalStep];unfold formStep
  rw [chooseE,rowK,condNZ (litNonzero 3 (by decide)),eqIfE',rowK,constE]
  simp only [litEq,show ¬(3:Nat)=1 by decide,ite_false,eqIfE',rowK,constE,biHModel]
  rw [lookL _ _ _ _ (litNonzero 3 (by decide)),lookR _ _ _ _ (litNonzero 3 (by decide))]
  rfl

theorem formNeg (a : M) : at1 formHeightPR (pairN (lit 4) a)=uHM (at1 formHeightPR a) := by
  rw [formEvalStep];unfold formStep
  rw [chooseE,rowK,condNZ (litNonzero 4 (by decide)),eqIfE',rowK,constE]
  simp only [litEq,show ¬(4:Nat)=1 by decide,show ¬(4:Nat)=3 by decide,ite_false,eqIfE',rowK,constE,unHModel]
  rw [lookA _ _ _ (litNonzero 4 (by decide))]
  rfl

theorem formAll (x a : M) : at1 formHeightPR (pairN (lit 5) (pairN x a))=uHM (at1 formHeightPR a) := by
  rw [formEvalStep];unfold formStep
  rw [chooseE,rowK,condNZ (litNonzero 5 (by decide)),eqIfE',rowK,constE]
  simp only [litEq,show ¬(5:Nat)=1 by decide,show ¬(5:Nat)=3 by decide,show ¬(5:Nat)=4 by decide,ite_false,eqIfE',rowK,constE,unHModel]
  rw [lookR _ _ _ _ (litNonzero 5 (by decide))]
  rfl

theorem termZeroOther (a : M) (h : a≠Z) : at1 termHeightPR (pairN (lit 1) a)=Z := by
  rw [termEvalStep];unfold termStep
  rw [chooseE,rowK,condNZ (litNonzero 1 (by decide)),eqIfSame,chooseE,rowA,condNZ h,Equations.zero]
  rw [rowK,constE]

theorem termOther (k a : M) (h0 : k≠Z) (h1 : k≠lit 1) (h2 : k≠lit 2) (h3 : k≠lit 3) (h4 : k≠lit 4) :
    at1 termHeightPR (pairN k a)=Z := by
  rw [termEvalStep];unfold termStep
  rw [chooseE,rowK,condNZ h0]
  simp only [eqIfE',rowK,constE,h1,h2,h3,h4,ite_false,Equations.zero]

theorem formOther (k a : M) (h0 : k≠Z) (h1 : k≠lit 1) (h3 : k≠lit 3) (h4 : k≠lit 4) (h5 : k≠lit 5) :
    at1 formHeightPR (pairN k a)=Z := by
  rw [formEvalStep];unfold formStep
  rw [chooseE,rowK,condNZ h0]
  simp only [eqIfE',rowK,constE,h1,h3,h4,h5,ite_false,Equations.zero]

#print axioms termBinary
#print axioms formAll
end PALogic.Spec.PA.NumericSyntax.Model
