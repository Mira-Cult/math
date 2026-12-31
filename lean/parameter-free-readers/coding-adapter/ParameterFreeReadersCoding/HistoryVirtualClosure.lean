import ParameterFreeReadersCoding.HistoryVirtualConstant
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat→List Nat→Bool}

def constantRowRead (p : PR 3) (t : ParameterFreeReaders.Term)
    (hC : B.operator 2=reachOK p t) (hi : 2<B.operators.length) (u : NTerm) :
    StandardProof B truth [((reachOK p t).at u),.row 2 u false] := by
  let R := reachOK p t
  have hf : B.closureFailure 2 R=.ex (.conj R R.neg) := by
    rw [Bank.closureFailure,hC,Formula.replaceLower _ _ _ (reachOKLower p t 2 (by decide))]
  apply StandardProof.cut _ (B.closureFailure 2 R)
  · exact .weaken (by simp [Sequent.Sub,R]) (.least 2 R u hi)
  · have d : StandardProof B truth [(B.closureFailure 2 R).neg] := by
      rw [hf]
      change StandardProof B truth [.all (.disj R.neg R)]
      apply StandardProof.all [] _
      exact mergeDisj _ _ _ (.identity R)
    exact .weaken (by simp [Sequent.Sub]) d

def constantRowWrite (p : PR 3) (t : ParameterFreeReaders.Term)
    (hC : B.operator 2=reachOK p t) (hi : 2<B.operators.length) (u : NTerm) :
    StandardProof B truth [.row 2 u true,((reachOK p t).at u).neg] :=
  .closure _ 2 u hi (by rw [hC]; exact .identity _)

/-- A literally accessible configuration child entails the actual
arithmetic history cone property in the constant auxiliary bank. -/
def configPointReach (p : PR 3) (t : ParameterFreeReaders.Term) (step : Nat)
    (hC : B.operator 2=reachOK p t) (hi : 2<B.operators.length) (c i d : NTerm) :
    StandardProof B truth [(reachOK p t).at d,.arith step [d,c,i] false,
      ((configOperatorAt 2 step).at c).neg] := by
  let A := (reachOK p t).at d
  let S := Formula.arith step [d,c,i] true
  let Γ := [A,S.neg]
  have q : StandardProof B truth (((configOperatorAt 2 step).at c).neg::Γ) := by
    have he : (configOperatorAt 2 step).at c=
        .all (.all (.disj (.arith step [.var 0,c.rename (fun k=>k+2),.var 1] false) (.row 2 (.var 0) true))) := by cases c <;> rfl
    rw [he]
    apply StandardProof.ex _ _ i
    have h₁ : ((Formula.all (.disj (.arith step [.var 0,c.rename (fun k=>k+2),.var 1] false)
      (.row 2 (.var 0) true))).neg).at i =
      .ex (.conj (.arith step [.var 0,c.rename Nat.succ,i.rename Nat.succ] true)
        (.row 2 (.var 0) false)) := by cases c <;> cases i <;> rfl
    rw [h₁]
    apply StandardProof.ex _ _ d
    have h₂ : (Formula.conj (.arith step [.var 0,c.rename Nat.succ,i.rename Nat.succ] true)
        (.row 2 (.var 0) false)).at d = .conj S (.row 2 d false) := by cases c <;> cases i <;> cases d <;> rfl
    rw [h₂]
    apply StandardProof.conj
    · exact .weaken (by simp [Sequent.Sub,Γ]) (.identity S)
    · exact .weaken (by simp [Sequent.Sub,Γ,A]) (constantRowRead p t hC hi d)
  exact .weaken (by simp [Sequent.Sub,Γ,S,Formula.neg,A]) q

def configToHistoryStep (p : PR 3) (t : ParameterFreeReaders.Term) (step : Nat)
    (hC : B.operator 2=reachOK p t) (hi : 2<B.operators.length) (c : NTerm) :
    StandardProof B truth [stepT p t step c,((configOperatorAt 2 step).at c).neg] := by
  unfold stepT
  apply StandardProof.all _ _
  apply StandardProof.all _ _
  apply mergeDisj
  have he : ((((configOperatorAt 2 step).at c).neg.rename Nat.succ).rename Nat.succ)=
      ((configOperatorAt 2 step).at (c.rename (fun k=>k+2))).neg := by cases c <;> rfl
  simp only [List.map_cons,List.map_nil,he]
  exact configPointReach p t step hC hi (c.rename (fun k=>k+2)) (.var 1) (.var 0)

/-- The true configuration transition row admits its ordinary closure
rule in the auxiliary bank even though that bank's third defining
operator is now the constant history cone. -/
def constantConfigClosure (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hC : B.operator 2=reachOK p t) (hj : 2<B.operators.length) (u : NTerm) :
    StandardProof B truth [.row 2 u true,((configOperatorAt 2 step).at u).neg] := by
  let R:=(reachOK p t).at u
  let S:=stepT p t step u
  apply StandardProof.cut _ R
  · apply StandardProof.cut _ S
    · exact .weaken (by simp [Sequent.Sub,S]) (configToHistoryStep p t step hC hj u)
    · exact .weaken (by simp [Sequent.Sub,S,R]) (coneClosure parity p t hHist lt eq step hLt hEq hStep hB hi u)
  · exact .weaken (by simp [Sequent.Sub,R]) (constantRowWrite p t hC hj u)

#print axioms constantConfigClosure
end ParameterFreeReaders.Buchholz.ID.ND
