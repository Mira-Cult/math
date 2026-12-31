import ParameterFreeReadersCoding.HistoryDirectInduction
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat → List Nat → Bool}

def parentAccessPointDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (h c : NTerm) : StandardProof B truth [accessCone p t h,
      (relationLiteral (reachPR p t) [h,c]).form false,(stepT p t step c).neg] := by
  unfold accessCone
  -- combine outside-good assumption and parent accessibility into implication
  apply StandardProof.disjunction
  let Γ : Sequent := [(good h p t).neg,.row 0 h true,
    (relationLiteral (reachPR p t) [h,c]).form false,(stepT p t step c).neg]
  change StandardProof B truth Γ
  apply StandardProof.cut Γ ((relationLiteral (validPR p t) [h]).form true)
  · exact .weaken (by simp [Sequent.Sub,Γ]) (reachValidClause parity p t h c)
  · apply StandardProof.cut _ (allChildren p t h)
    · exact .weaken (by simp [Sequent.Sub,Γ,parentContext,Atom.form,Formula.neg])
        (allChildrenProofDirect parity p t hHist lt eq step hLt hEq hStep hB hi h c)
    · exact .weaken (by simp [Sequent.Sub,Γ])
        (parentRowFromChildren parity p t hHist eq hEq hB hi h)

def configReachProofDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (i lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hC : B.operator i=configOperatorAt i step) (hic : i<B.operators.length)
    (c : NTerm) : StandardProof B truth [(reachOK p t).at c,.row i c false] := by
  let F := reachOK p t
  have d : StandardProof B truth [(B.closureFailure i F).neg] := by
    rw [configClosureFormula p t i step hC]
    apply StandardProof.all [] _
    apply mergeDisj
    unfold reachOK
    apply StandardProof.all _ _
    apply mergeDisj
    simp only [List.map_cons,List.map_nil,Formula.neg_rename,stepTRename]
    exact parentAccessPointDirect parity p t hHist lt eq step hLt hEq hStep hB hi (.var 0) (.var 1)
  apply StandardProof.cut _ (B.closureFailure i F)
  · exact .weaken (by simp [Sequent.Sub,F]) (.least i F c hic)
  · exact .weaken (by simp [Sequent.Sub]) d

def rootGoodPointDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) 
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (y : NTerm) : StandardProof B truth [.row 0 y true,
      (relationLiteral (outsidePR p t) [.num 1,y]).form false] := by
  let O := relationLiteral (outsidePR p t) [.num 1,y]
  let P : Atom := ⟨lt,[.num 0,y]⟩
  let V := relationLiteral (validPR p t) [y]
  let Γ := [Formula.row 0 y true,O.form false]
  change StandardProof B truth Γ
  apply StandardProof.cut Γ (P.form true)
  · have d := clause (B:=B) (truth:=truth) [P] [O] (by
      intro env hs
      have ho := (outsideAtom parity p t (.num 1) y env).mp (hs O (by simp))
      exact ⟨P,by simp,(hLt 0 _).mpr (outsideRootInvalid ho).1⟩)
    exact .weaken (by simp [Sequent.Sub,Γ]) d
  · apply StandardProof.cut _ (V.form false)
    · have d := clause (B:=B) (truth:=truth) [] [V,O] (by
        intro env hs
        have ho := (outsideAtom parity p t (.num 1) y env).mp (hs O (by simp))
        exact False.elim ((outsideRootInvalid ho).2 ((validAtom parity p t y env).mp (hs V (by simp)))))
      exact .weaken (by simp [Sequent.Sub,Γ]) d
    · exact .weaken (by simp [Sequent.Sub,Γ,P,V,Atom.form,Formula.neg])
        (padPointDirect parity p t hHist lt hLt hB hi y)

def rootGoodDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) 
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    :
    StandardProof B truth [good (.num 1) p t] := by
  unfold good
  apply StandardProof.all [] _
  exact mergeDisj [] _ _ (rootGoodPointDirect parity p t hHist lt hLt hB hi (.var 0))

/-- Direct history root from the arithmetic cone predicate at actual
initial configuration. No additional inductive row is used. -/
def rootFromReach (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (dReach : StandardProof B truth [(reachOK p t).at (.num (configCode (.eval t [] .done)))]) :
    StandardProof B truth [.row 0 (.num 1) true] := by
  let c := NTerm.num (configCode (.eval t [] .done))
  let h := NTerm.num 1
  let T := (reachOK p t).at c
  let R := relationLiteral (reachPR p t) [h,c]
  let A := accessCone p t h
  let F := good h p t
  let P := Formula.row 0 h true
  change StandardProof B truth [P]
  apply StandardProof.cut _ T
  · exact .weaken (by simp [Sequent.Sub,T,c]) dReach
  · apply StandardProof.cut _ A
    · apply StandardProof.cut _ (R.form true)
      · exact .weaken (by simp [Sequent.Sub,R,h,c]) (initialReachClause (B:=B) parity p t)
      · exact .weaken (by simp [Sequent.Sub,T,A,R,Atom.form,Formula.neg])
          (reachPoint (B:=B) (truth:=truth) p t c h)
    · have ha : A.neg=.conj F P.neg := by simp [A,accessCone,F,P,Formula.neg,Formula.neg_neg]
      rw [ha]
      apply StandardProof.conj
      · exact .weaken (by simp [Sequent.Sub,F,h]) (rootGoodDirect parity p t hHist lt hLt hB hi)
      · exact .weaken (by simp [Sequent.Sub,P,Formula.neg_neg]) (.identity P.neg)

def topLowerPointDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (y : NTerm) :
    StandardProof B truth [.row 0 y true,.arith 0 [y,.num 0] false,.row 0 (.num 1) false] := by
  let V := relationLiteral (validPR p t) [y]
  let L : Atom := ⟨0,[y,.num 0]⟩
  let P : Atom := ⟨lt,[.num 0,y]⟩
  let C := relationLiteral (conePR p t) [.num 1,y]
  let Γ := [Formula.row 0 y true,L.form false,Formula.row 0 (.num 1) false]
  change StandardProof B truth Γ
  apply StandardProof.cut Γ (V.form true)
  · apply StandardProof.cut _ (P.form true)
    · have d := clause (B:=B) (truth:=truth) [P] [L] (by
        intro env hs
        have h := (hHist (y.eval env) 0).mp (hs L (by simp))
        exact ⟨P,by simp,(hLt 0 _).mpr ((augmentedHistoryPRExact p t (y.eval env) 0).mp h).1⟩)
      exact .weaken (by simp [Sequent.Sub,Γ]) d
    · exact .weaken (by simp [Sequent.Sub,Γ,P,V,Atom.form,Formula.neg])
        (padPointDirect parity p t hHist lt hLt hB hi y)
  · apply StandardProof.cut _ (C.form true)
    · have d := clause (B:=B) (truth:=truth) [C] [V] (by
        intro env hs
        exact ⟨C,by simp,(coneAtom parity p t (.num 1) y env).mpr
          (rootCone ((validAtom parity p t y env).mp (hs V (by simp))))⟩)
      exact .weaken (by simp [Sequent.Sub,Γ,V,Atom.form,Formula.neg]) d
    · exact .weaken (by simp [Sequent.Sub,Γ,C,Atom.form,Formula.neg])
        (coneToRow parity p t hHist eq hEq hB hi (.num 1) y)

def topFromRootDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (dRoot : StandardProof B truth [.row 0 (.num 1) true]) :
    StandardProof B truth [.row 0 (.num 0) true] := by
  apply StandardProof.cut _ (.row 0 (.num 1) true)
  · exact .weaken (by simp [Sequent.Sub]) dRoot
  · have d : StandardProof B truth [.row 0 (.num 0) true,.row 0 (.num 1) false] := by
      apply StandardProof.closure _ _ _ hi
      rw [hB]
      change StandardProof B truth [.all _,.row 0 (.num 1) false]
      apply StandardProof.all _ _
      exact mergeDisj _ _ _ (topLowerPointDirect parity p t hHist lt eq hLt hEq hB hi (.var 0))
    exact .weaken (by simp [Sequent.Sub,Formula.neg]) d

def historyTopFromReach (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (dReach : StandardProof B truth [(reachOK p t).at (.num (configCode (.eval t [] .done)))]) :
    StandardProof B truth [.row 0 (.num 0) true] :=
  topFromRootDirect parity p t hHist lt eq hLt hEq hB hi
    (rootFromReach parity p t hHist lt hLt hB hi dReach)

def historyTopFromConfigDirect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (i lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step) (hB : B.operator 0=accessibilityOperatorAt 0 0)
    (hi : 0<B.operators.length) (hC : B.operator i=configOperatorAt i step) (hic : i<B.operators.length)
    (dCfg : StandardProof B truth [.row i (.num (configCode (.eval t [] .done))) true]) :
    StandardProof B truth [.row 0 (.num 0) true] := by
  apply historyTopFromReach parity p t hHist lt eq hLt hEq hB hi
  let c := NTerm.num (configCode (.eval t [] .done))
  apply StandardProof.cut _ (.row i c true)
  · exact .weaken (by simp [Sequent.Sub,c]) dCfg
  · exact .weaken (by simp [Sequent.Sub,Formula.neg,c])
      (configReachProofDirect parity p t hHist i lt eq step hLt hEq hStep hB hi hC hic c)

#print axioms parentAccessPointDirect
#print axioms configReachProofDirect
#print axioms historyTopFromReach
#print axioms historyTopFromConfigDirect
end ParameterFreeReaders.Buchholz.ID.ND
