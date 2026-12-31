import OrdinalAnalysisAdaptersOrbitPositionsTyped436.NumericTerms
import NativeSelectedSemantics
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping
open NativeLongAsk.ParametricPR.Typed (cnIter cnIterTerm)
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {A : Ty}

theorem unitKind (g : Nat) (Δ : List Kind) : Graded g Δ NativeLongAsk.Unit .star :=
  .all (allowedStar g) (.arr (varZeroG g Δ) (varZeroG g Δ))

def unitTm : Tm g Δ Γ NativeLongAsk.Unit :=
  Tm.gen (Tm.lam (varZeroG _ _) (Tm.var 0 rfl (varZeroG _ _)))

/-- Pure branch selection using delayed Unit→A thunks. The unchosen
alternative is not evaluated, even when its package coordinate
is outside the representation's valid domain. -/
def chooseNumeralLazy (n : Tm g Δ Γ CN) (z s : Tm g Δ Γ A)
    (hA : Graded g Δ A .star) : Tm g Δ Γ A := by
  let Th:=Ty.arr NativeLongAsk.Unit A
  have hTh : Graded g Δ Th .star := .arr (unitKind _ _) hA
  let zt := Tm.lam (unitKind _ _) (z.weak NativeLongAsk.Unit)
  let st := Tm.lam (unitKind _ _) (s.weak NativeLongAsk.Unit)
  let step := Tm.lam hTh (st.weak Th)
  exact (cnIter n hTh step zt).app unitTm

def rawUnit : Term := .gen .star (.lam (.var 0) (.var 0))
def rawThunkA (t : Term) : Term := .lam NativeLongAsk.Unit (t.ren (·+1))

def rawChooseLazy (A : Ty) (n z s : Term) : Term :=
  let Th := Ty.arr NativeLongAsk.Unit A
  .app (.app (.app (.spec n Th) (.lam Th ((rawThunkA s).ren (·+1)))) (rawThunkA z)) rawUnit

theorem chooseLazyTerm (n : Tm g Δ Γ CN) (z s : Tm g Δ Γ A) (hA : Graded g Δ A .star) :
    (chooseNumeralLazy n z s hA).term=rawChooseLazy A n.term z.term s.term := rfl

theorem rawUnitValue : Value rawUnit := .gen _ _
theorem rawThunkAValue (t : Term) : Value (rawThunkA t) := .lam _ _
theorem rawThunkAApply (t : Term) : Silent (.app (rawThunkA t) rawUnit) t := by
  have h:=silentBeta NativeLongAsk.Unit (t.ren (·+1)) rawUnitValue
  rw [plugLift] at h
  exact h

theorem rawChooseLazyRun (A : Ty) (n z s : Term) {k : Nat} (h : NumRep k n) :
    Silent (rawChooseLazy A n z s) (if k=0 then z else s) := by
  let Th:=Ty.arr NativeLongAsk.Unit A
  let f:=Term.lam Th ((rawThunkA s).ren (·+1))
  let x:=rawThunkA z
  have vf : Value f := .lam _ _
  have vx : Value x := rawThunkAValue _
  have iter (m : Nat) :
      ValueIteration f m x (if m=0 then x else rawThunkA s) := by
    induction m with
    | zero=>exact .zero _ vx
    | succ m ih=>
      have vy : Value (if m=0 then x else rawThunkA s) := by
        split <;> first | exact vx | exact rawThunkAValue _
      have e:=silentBeta Th ((rawThunkA s).ren (·+1)) vy
      rw [plugLift] at e
      exact .succ ih e (rawThunkAValue _)
  have h' := numEliminate h Th vf vx (iter k)
  have e:=silentAppL h' rawUnit
  by_cases hk:k=0
  · rw [ite_eq_left hk] at e ⊢
    exact silentTrans e (rawThunkAApply z)
  · rw [ite_eq_right hk] at e ⊢
    exact silentTrans e (rawThunkAApply s)

theorem chooseLazyRun (n : Tm g Δ Γ CN) (z s : Tm g Δ Γ A) (hA : Graded g Δ A .star)
    {k : Nat} (h : NumRep k n.term) :
    Silent (chooseNumeralLazy n z s hA).term (if k=0 then z.term else s.term) := by
  rw [chooseLazyTerm]
  exact rawChooseLazyRun A _ _ _ h

#print axioms chooseLazyRun
end NativeLongAsk.IterativeCollapseTerms
