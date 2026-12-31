import ParameterFreeReadersCoding.HistoryChildGood
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat → List Nat → Bool}

def stepT (p : PR 3) (t : ParameterFreeReaders.Term) (step : Nat) (c : NTerm) : Formula :=
  .all (.all (.disj (.arith step [.var 0,c.rename (fun k=>k+2),.var 1] false)
    ((reachOK p t).at (.var 0))))

theorem stepTRename (p : PR 3) (t : ParameterFreeReaders.Term) (step : Nat) (c : NTerm) (r : Nat→Nat) :
    (stepT p t step c).rename r=stepT p t step (c.rename r) := by cases c <;> rfl

theorem reachOKRename (p : PR 3) (t : ParameterFreeReaders.Term) (c : NTerm) (r : Nat→Nat) :
    ((reachOK p t).at c).rename r=(reachOK p t).at (c.rename r) := by cases c <;> rfl

def stepTPoint (p : PR 3) (t : ParameterFreeReaders.Term) (step : Nat) (c i d : NTerm) :
    StandardProof B truth [(reachOK p t).at d,.arith step [d,c,i] false,(stepT p t step c).neg] := by
  let A := (reachOK p t).at d
  let S := Formula.arith step [d,c,i] true
  let Γ := [A,S.neg]
  have q : StandardProof B truth ((stepT p t step c).neg::Γ) := by
    unfold stepT
    apply StandardProof.ex _ _ i
    have h₁ : ((Formula.all (.disj (.arith step [.var 0,c.rename (fun k=>k+2),.var 1] false)
      ((reachOK p t).at (.var 0)))).neg).at i =
      .ex (.conj (.arith step [.var 0,c.rename Nat.succ,i.rename Nat.succ] true)
        ((reachOK p t).at (.var 0)).neg) := by cases c <;> cases i <;> rfl
    rw [h₁]
    apply StandardProof.ex _ _ d
    have h₂ : (Formula.conj (.arith step [.var 0,c.rename Nat.succ,i.rename Nat.succ] true)
        ((reachOK p t).at (.var 0)).neg).at d = .conj S A.neg := by cases c <;> cases i <;> cases d <;> rfl
    rw [h₂]
    apply StandardProof.conj
    · exact .weaken (by simp [Sequent.Sub,Γ]) (.identity S)
    · exact .weaken (by simp [Sequent.Sub,Γ,A,Formula.neg_neg]) (.identity A.neg)
  exact .weaken (by simp [Sequent.Sub,Γ,S,Formula.neg,A]) q

def StepParity (truth : Nat → List Nat → Bool) (p : PR 3) (step : Nat) : Prop :=
  ∀ d c i,truth step [d,c,i]=true ↔ test (runtimePR p) c i=d+1

def endpointInputs (p : PR 3) (t : ParameterFreeReaders.Term) (h c i w d : NTerm) : List Atom :=
  [relationLiteral (reachPR p t) [h,c],graphLiteral childPR [h,i] w,
    relationLiteral (validPR p t) [w],graphLiteral (endpointPR p t) [w] d]

def endpointReachClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (h c i w d : NTerm) :
    StandardProof B truth ((relationLiteral (reachPR p t) [w,d]).form true ::
      (endpointInputs p t h c i w d).map (fun a=>a.form false)) :=
  clause [relationLiteral (reachPR p t) [w,d]] (endpointInputs p t h c i w d) (by
    intro env hs
    have hv := (validAtom parity p t w env).mp (hs _ (by simp [endpointInputs]))
    have he := (endpointAtom parity p t w d env).mp (hs _ (by simp [endpointInputs]))
    exact ⟨_,by simp,(reachAtom parity p t w d env).mpr (by rw [he]; exact validEndpoint hv)⟩)

def endpointStepClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (step : Nat) (hStep : StepParity truth p step) (h c i w d : NTerm) :
    StandardProof B truth (Formula.arith step [d,c,i] true ::
      (endpointInputs p t h c i w d).map (fun a=>a.form false)) :=
  clause [⟨step,[d,c,i]⟩] (endpointInputs p t h c i w d) (by
    intro env hs
    have hr := (reachAtom parity p t h c env).mp (hs _ (by simp [endpointInputs]))
    have hg := (childAtom parity h i w env).mp (hs _ (by simp [endpointInputs]))
    have hv := (validAtom parity p t w env).mp (hs _ (by simp [endpointInputs]))
    have he := (endpointAtom parity p t w d env).mp (hs _ (by simp [endpointInputs]))
    rw [hg] at hv he
    exact ⟨⟨step,[d,c,i]⟩,by simp,(hStep (d.eval env) (c.eval env) (i.eval env)).mpr (by rw [he]; exact childReach hr hv)⟩)

def childAccessContext (p : PR 3) (t : ParameterFreeReaders.Term) (lt step : Nat)
    (h c i w : NTerm) : Sequent :=
  [(relationLiteral (reachPR p t) [h,c]).form false,(stepT p t step c).neg] ++
    childOutsideContext p t lt h i w

theorem childAccessContextRename (p : PR 3) (t : ParameterFreeReaders.Term) (lt step : Nat)
    (h c i w : NTerm) (r : Nat→Nat) :
    (childAccessContext p t lt step h c i w).map (Formula.rename r)=
      childAccessContext p t lt step (h.rename r) (c.rename r) (i.rename r) (w.rename r) := by
  simp only [childAccessContext,List.map_append,List.map_cons,List.map_nil,relationRename,Formula.neg_rename,
    stepTRename,childOutsideContextRename]

theorem accessConeRename (p : PR 3) (t : ParameterFreeReaders.Term) (h : NTerm) (r : Nat→Nat) :
    (accessCone p t h).rename r=accessCone p t (h.rename r) := by cases h <;> rfl

/-- One actual valid child root is accessible at label i, assuming
config-reach cone accessibility for every successor configuration,
and earlier valid child roots. -/
def childAccessPoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (h c i w : NTerm) :
    StandardProof B truth (.row 0 w true::childAccessContext p t lt step h c i w) := by
  let Γ := Formula.row 0 w true::childAccessContext p t lt step h c i w
  change StandardProof B truth Γ
  apply bindGraphClosed (endpointPR p t) [w] Γ (prGraphTotal parity _ [w] rfl)
  let h' := h.rename Nat.succ
  let c' := c.rename Nat.succ
  let i' := i.rename Nat.succ
  let w' := w.rename Nat.succ
  let d := NTerm.var 0
  let E := graphLiteral (endpointPR p t) [w'] d
  let T := (reachOK p t).at d
  let S := Formula.arith step [d,c',i'] true
  let R := relationLiteral (reachPR p t) [w',d]
  let A := accessCone p t w'
  let F := good w' p t
  let P := Formula.row 0 w' true
  let Δ := E.form false::P::childAccessContext p t lt step h' c' i' w'
  have he : (graphAtom (endpointPR p t) ([w].map (NTerm.rename Nat.succ)) d).neg::
      Γ.map (Formula.rename Nat.succ)=Δ := by
    simp only [Γ,Δ,List.map_cons,List.map_nil,childAccessContextRename]
    rfl
  rw [he]
  apply StandardProof.cut Δ T
  · apply StandardProof.cut _ S
    · exact .weaken (by simp [Sequent.Sub,Δ,S,E,endpointInputs,childAccessContext,childOutsideContext])
        (endpointStepClause parity p t step hStep h' c' i' w' d)
    · exact .weaken (by simp [Sequent.Sub,Δ,S,T,Formula.neg,childAccessContext])
        (stepTPoint (B:=B) (truth:=truth) p t step c' i' d)
  · apply StandardProof.cut _ A
    · apply StandardProof.cut _ (R.form true)
      · exact .weaken (by simp [Sequent.Sub,Δ,R,E,endpointInputs,childAccessContext,childOutsideContext])
          (endpointReachClause parity p t h' c' i' w' d)
      · exact .weaken (by simp [Sequent.Sub,Δ,T,A,R,Atom.form,Formula.neg])
          (reachPoint (B:=B) (truth:=truth) p t d w')
    · have ha : A.neg=.conj F P.neg := by simp [A,accessCone,F,P,Formula.neg,Formula.neg_neg]
      rw [ha]
      apply StandardProof.conj
      · exact .weaken (by simp [Sequent.Sub,Δ,F,childAccessContext,childOutsideContext])
          (childGood parity p t hHist lt eq hLt hEq hB hi h' i' w')
      · exact .weaken (by simp [Sequent.Sub,Δ,P,Formula.neg_neg]) (.identity P.neg)

#print axioms childAccessPoint
end ParameterFreeReaders.Buchholz.ID.ND
