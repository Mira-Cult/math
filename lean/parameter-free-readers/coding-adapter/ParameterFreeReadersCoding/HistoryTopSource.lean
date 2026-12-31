import ParameterFreeReadersCoding.HistoryPadding
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat → List Nat → Bool}

def rootGoodPoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (j lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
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
        (padPoint parity p t hHist j lt eq hLt hEq hB hi hN hj y)

def rootGood (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (j lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length) :
    StandardProof B truth [good (.num 1) p t] := by
  unfold good
  apply StandardProof.all [] _
  exact mergeDisj [] _ _ (rootGoodPoint parity p t hHist j lt eq hLt hEq hB hi hN hj (.var 0))

def initialReachClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term) :
    StandardProof B truth [(relationLiteral (reachPR p t) [.num 1,.num (configCode (.eval t [] .done))]).form true] :=
  clause [relationLiteral (reachPR p t) [.num 1,.num (configCode (.eval t [] .done))]] [] (by
    intro env _
    exact ⟨_,by simp,(reachAtom parity p t (.num 1) (.num (configCode (.eval t [] .done))) env).mpr (rootReach p t)⟩)

def initialRootAccess (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (i j lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hC : B.operator i=configOperatorAt i step) (hic : i<B.operators.length)
    (dCfg : StandardProof B truth [.row i (.num (configCode (.eval t [] .done))) true]) :
    StandardProof B truth [.row 0 (.num 1) true] := by
  let c := NTerm.num (configCode (.eval t [] .done))
  let h := NTerm.num 1
  let T := (reachOK p t).at c
  let R := relationLiteral (reachPR p t) [h,c]
  let A := accessCone p t h
  let F := good h p t
  let P := Formula.row 0 h true
  let X := Formula.row i c true
  change StandardProof B truth [P]
  apply StandardProof.cut _ X
  · exact .weaken (by simp [Sequent.Sub,X,c]) dCfg
  · apply StandardProof.cut _ T
    · exact .weaken (by simp [Sequent.Sub,T,X,Formula.neg])
        (configReachProof parity p t hHist i j lt eq step hLt hEq hStep hB hi hN hj hC hic c)
    · apply StandardProof.cut _ A
      · apply StandardProof.cut _ (R.form true)
        · exact .weaken (by simp [Sequent.Sub,R,h,c]) (initialReachClause (B:=B) parity p t)
        · exact .weaken (by simp [Sequent.Sub,T,A,R,Atom.form,Formula.neg])
            (reachPoint (B:=B) (truth:=truth) p t c h)
      · have ha : A.neg=.conj F P.neg := by simp [A,accessCone,F,P,Formula.neg,Formula.neg_neg]
        rw [ha]
        apply StandardProof.conj
        · exact .weaken (by simp [Sequent.Sub,F,h])
            (rootGood parity p t hHist j lt eq hLt hEq hB hi hN hj)
        · exact .weaken (by simp [Sequent.Sub,P,Formula.neg_neg]) (.identity P.neg)

def topLowerPoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (j lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length) (y : NTerm) :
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
        (padPoint parity p t hHist j lt eq hLt hEq hB hi hN hj y)
  · apply StandardProof.cut _ (C.form true)
    · have d := clause (B:=B) (truth:=truth) [C] [V] (by
        intro env hs
        exact ⟨C,by simp,(coneAtom parity p t (.num 1) y env).mpr
          (rootCone ((validAtom parity p t y env).mp (hs V (by simp))))⟩)
      exact .weaken (by simp [Sequent.Sub,Γ,V,Atom.form,Formula.neg]) d
    · exact .weaken (by simp [Sequent.Sub,Γ,C,Atom.form,Formula.neg])
        (coneToRow parity p t hHist eq hEq hB hi (.num 1) y)

def topFromRoot (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (j lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (dRoot : StandardProof B truth [.row 0 (.num 1) true]) :
    StandardProof B truth [.row 0 (.num 0) true] := by
  apply StandardProof.cut _ (.row 0 (.num 1) true)
  · exact .weaken (by simp [Sequent.Sub]) dRoot
  · have d : StandardProof B truth [.row 0 (.num 0) true,.row 0 (.num 1) false] := by
      apply StandardProof.closure _ _ _ hi
      rw [hB]
      change StandardProof B truth [.all _,.row 0 (.num 1) false]
      apply StandardProof.all _ _
      exact mergeDisj _ _ _ (topLowerPoint parity p t hHist j lt eq hLt hEq hB hi hN hj (.var 0))
    exact .weaken (by simp [Sequent.Sub,Formula.neg]) d

/-- Literal ordinary finite-ID accessibility of the added greatest point
of the actual padded full-history KB order, generated from a finite
configuration-row proof of the actual initial configuration.
No correctness premise about the ordinal comparison is assumed. -/
def historyTopFromConfig (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (i j lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hC : B.operator i=configOperatorAt i step) (hic : i<B.operators.length)
    (dCfg : StandardProof B truth [.row i (.num (configCode (.eval t [] .done))) true]) :
    StandardProof B truth [.row 0 (.num 0) true] :=
  topFromRoot parity p t hHist j lt eq hLt hEq hB hi hN hj
    (initialRootAccess parity p t hHist i j lt eq step hLt hEq hStep hB hi hN hj hC hic dCfg)

#print axioms historyTopFromConfig
end ParameterFreeReaders.Buchholz.ID.ND
