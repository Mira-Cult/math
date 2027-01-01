import GradedClocks.ClosedOpening.Interfaces
import ParameterFreeReaders.Language
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders
/-- The stored folds are kept polymorphic: their finite level is not
counted as zero in this upper-bound translation. Each universal gets
one argument supplying a default value at its bound type. -/
def valueType : Form → Ty
 | .out => .arr .nat .nat
 | .slot i => .var i
 | .arr a b => .arr (valueType a) (valueType b)
 | .closed b | .fold b => .all (.arr (.var 0) (valueType b))

theorem closedMono (A : Ty) {m n : Nat} (h : A.closedAt m) (hm : m≤n) :
    A.closedAt n := by
 induction A generalizing m n with
 | nat => trivial
 | var i => exact Nat.lt_of_lt_of_le h hm
 | arr a b ia ib => exact ⟨ia h.1 hm,ib h.2 hm⟩
 | all b ih => exact ih h (by omega)

theorem valueTypeClosed (A : Form) (z : Nat) (h : A.fits z) : (valueType A).closedAt z := by
 induction A generalizing z with
 | out => simp [valueType,Ty.closedAt]
 | slot i => change i<z; exact of_decide_eq_true h
 | arr a b ia ib =>
   obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp h
   exact ⟨ia _ ha,ib _ hb⟩
 | closed b ih =>
   exact ⟨by change 0<z+1; omega,closedMono _ (ih 1 h) (by omega)⟩
 | fold b ih =>
   exact ⟨by change 0<z+1; omega,closedMono _ (ih 1 ((Bool.and_eq_true _ _).mp h).1) (by omega)⟩

theorem valueTypePF (A : Form) (z : Nat) (h : A.fits z) : (valueType A).parameterFree := by
 induction A generalizing z with
 | out => simp [valueType,Ty.parameterFree]
 | slot => trivial
 | arr a b ia ib =>
   obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp h
   exact ⟨ia _ ha,ib _ hb⟩
 | closed b ih => exact ⟨⟨by change 0<1; omega,valueTypeClosed _ _ h⟩, trivial,ih 1 h⟩
 | fold b ih =>
   obtain ⟨h,_⟩ := (Bool.and_eq_true _ _).mp h
   exact ⟨⟨by change 0<1; omega,valueTypeClosed _ _ h⟩,trivial,ih 1 h⟩

theorem renameClosed (A : Ty) (z : Nat) (h : A.closedAt z)
    (σ : Nat → Nat) (hi : ∀ i, i<z → σ i=i) :
    A.rename σ=A := by
 induction A generalizing z σ with
 | nat => rfl
 | var i => simp only [Ty.rename]; rw [hi i h]
 | arr a b ia ib => simp only [Ty.rename]; rw [ia _ h.1 _ hi,ib _ h.2 _ hi]
 | all b ih =>
   apply congrArg Ty.all
   apply ih (z+1) h
   intro i ht
   cases i with
   | zero => rfl
   | succ i => simp [Ty.liftRen,hi i (by omega : i<z)]

theorem substClosed (A : Ty) (z : Nat) (h : A.closedAt z)
    (σ : Nat → Ty) (hi : ∀ i, i<z → σ i=.var i) :
    A.subst σ=A := by
 induction A generalizing z σ with
 | nat => rfl
 | var i => exact hi i h
 | arr a b ia ib => simp only [Ty.subst]; rw [ia _ h.1 _ hi,ib _ h.2 _ hi]
 | all b ih =>
   apply congrArg Ty.all
   apply ih (z+1) h
   intro i ht
   cases i with
   | zero => rfl
   | succ i => simp [Ty.liftSub,hi i (by omega : i<z),Ty.rename]

theorem raiseValueType (A : Form) (z : Nat) (h : A.fits z) :
    valueType A.raise = (valueType A).rename Nat.succ := by
 induction A generalizing z with
 | out | slot => rfl
 | arr a b ia ib =>
   obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp h
   simp only [Form.raise,valueType,Ty.rename]; rw [ia _ ha,ib _ hb]
 | closed b ih =>
   change valueType (.closed b) = (valueType (.closed b)).rename Nat.succ
   exact (renameClosed _ 0 (valueTypeClosed (.closed b) 0 h) _ (by omega)).symm
 | fold b ih =>
   change valueType (.fold b) = (valueType (.fold b)).rename Nat.succ
   exact (renameClosed _ 0 (valueTypeClosed (.fold b) 0 h) _ (by omega)).symm

theorem plugValueType (A D : Form) (h : A.fits 1) :
    valueType (Form.plug D A)=(valueType A).instantiate (valueType D) := by
 induction A with
 | out => rfl
 | slot i =>
   have hi : i<1 := of_decide_eq_true h
   have e : i=0 := by omega
   subst i
   rfl
 | arr a b ia ib =>
   obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp h
   simp only [Form.plug,valueType,Ty.instantiate,Ty.subst] at *; rw [ia ha,ib hb]
 | closed b ih =>
   change valueType (.closed b) = (valueType (.closed b)).instantiate (valueType D)
   exact (substClosed _ 0 (valueTypeClosed (.closed b) 0 h) _ (by omega)).symm
 | fold b ih =>
   change valueType (.fold b) = (valueType (.fold b)).instantiate (valueType D)
   exact (substClosed _ 0 (valueTypeClosed (.fold b) 0 h) _ (by omega)).symm

#print axioms valueTypeClosed
#print axioms valueTypePF
#print axioms raiseValueType
#print axioms plugValueType
end Aperture.Graded.Port.DirectReader
