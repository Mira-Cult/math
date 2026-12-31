import ParameterFreeReadersCoding.HistoryChildInduction
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat → List Nat → Bool}

def allChildPoint (p : PR 3) (t : ParameterFreeReaders.Term) (h j w : NTerm) :
    StandardProof B truth [.row 0 w true,(graphLiteral childPR [h,j] w).form false,
      (relationLiteral (validPR p t) [w]).form false,(allChildren p t h).neg] := by
  let C := childOKAt p t h j
  let Γ := [Formula.row 0 w true,(graphLiteral childPR [h,j] w).form false,
    (relationLiteral (validPR p t) [w]).form false]
  have d : StandardProof B truth ((allChildren p t h).neg::Γ) := by
    unfold allChildren
    apply StandardProof.ex _ _ j
    rw [Formula.at,Formula.neg_subst,←Formula.at,childTemplateAt]
    exact .weaken (by simp [Sequent.Sub,Γ]) (childPoint (B:=B) (truth:=truth) p t h j w)
  exact .weaken (by simp [Sequent.Sub,Γ]) d

def allBranchPoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (h z j : NTerm) : StandardProof B truth [.row 0 z true,
      (relationLiteral (branchPR p t) [h,z,j]).form false,(allChildren p t h).neg] := by
  let Γ : Sequent := [.row 0 z true,(relationLiteral (branchPR p t) [h,z,j]).form false,
    (allChildren p t h).neg]
  change StandardProof B truth Γ
  apply bindGraphClosed childPR [h,j] Γ (prGraphTotal parity childPR [h,j] rfl)
  let h' := h.rename Nat.succ
  let z' := z.rename Nat.succ
  let j' := j.rename Nat.succ
  let w := NTerm.var 0
  let C := relationLiteral (conePR p t) [w,z']
  let V := relationLiteral (validPR p t) [w]
  let G := graphLiteral childPR [h',j'] w
  let S := relationLiteral (branchPR p t) [h',z',j']
  let D := (allChildren p t h').neg
  let Δ := [G.form false,.row 0 z' true,S.form false,D]
  have he : (graphAtom childPR ([h,j].map (NTerm.rename Nat.succ)) w).neg ::
      Γ.map (Formula.rename Nat.succ)=Δ := by
    simp only [Γ,Δ,List.map_cons,List.map_nil,relationRename,Formula.neg_rename,allChildrenRename]
    rfl
  rw [he]
  apply StandardProof.cut Δ (.row 0 w true)
  · apply StandardProof.cut _ (V.form true)
    · exact .weaken (by simp [Sequent.Sub,Δ,V,S,G]) (branchValidClause parity p t h' z' j' w)
    · exact .weaken (by simp [Sequent.Sub,Δ,V,G,D,Atom.form,Formula.neg])
        (allChildPoint (B:=B) (truth:=truth) p t h' j' w)
  · apply StandardProof.cut _ (C.form true)
    · exact .weaken (by simp [Sequent.Sub,Δ,C,S,G]) (branchConeClause parity p t h' z' j' w)
    · exact .weaken (by simp [Sequent.Sub,Δ,C,Atom.form,Formula.neg])
        (coneToRow parity p t hHist eq hEq hB hi w z')

def parentSplitClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (h z j : NTerm) :
    StandardProof B truth [(relationLiteral (outsidePR p t) [h,z]).form true,
      (relationLiteral (branchPR p t) [h,z,j]).form true,
      .arith 0 [z,h] false,(graphLiteral firstLabelPR [h,z] j).form false] :=
  clause [relationLiteral (outsidePR p t) [h,z],relationLiteral (branchPR p t) [h,z,j]]
    [⟨0,[z,h]⟩,graphLiteral firstLabelPR [h,z] j] (by
      intro env hs
      have hr := (hHist (z.eval env) (h.eval env)).mp (hs ⟨0,[z,h]⟩ (by simp))
      have hj := (labelAtom parity h z j env).mp (hs _ (by simp))
      by_cases he : cone p t (h.eval env) (z.eval env)
      · have hn : z.eval env≠h.eval env := by intro e; rw [e] at hr; exact lowerIrrefl _ _ _ hr
        exact ⟨_,by simp,(branchAtom parity p t h z j env).mpr (by rw [hj]; exact coneSplit he hn)⟩
      · exact ⟨_,by simp,(outsideAtom parity p t h z env).mpr ⟨hr,he⟩⟩)

def parentLowerPoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (h z : NTerm) : StandardProof B truth [.row 0 z true,.arith 0 [z,h] false,
      (allChildren p t h).neg,(good h p t).neg] := by
  let Γ : Sequent := [.row 0 z true,.arith 0 [z,h] false,(allChildren p t h).neg,(good h p t).neg]
  apply bindGraphClosed firstLabelPR [h,z] Γ (prGraphTotal parity _ [h,z] rfl)
  let h' := h.rename Nat.succ
  let z' := z.rename Nat.succ
  let j := NTerm.var 0
  let J := graphLiteral firstLabelPR [h',z'] j
  let O := relationLiteral (outsidePR p t) [h',z']
  let S := relationLiteral (branchPR p t) [h',z',j]
  let Δ := [J.form false,.row 0 z' true,.arith 0 [z',h'] false,
    (allChildren p t h').neg,(good h' p t).neg]
  have he : (graphAtom firstLabelPR ([h,z].map (NTerm.rename Nat.succ)) j).neg::
      Γ.map (Formula.rename Nat.succ)=Δ := by
    simp only [Γ,Δ,List.map_cons,List.map_nil,Formula.neg_rename,allChildrenRename,goodRename]
    rfl
  rw [he]
  apply StandardProof.cut Δ (O.form true)
  · apply StandardProof.cut _ (S.form true)
    · exact .weaken (by simp [Sequent.Sub,Δ,O,S,J])
        (parentSplitClause parity p t hHist h' z' j)
    · exact .weaken (by simp [Sequent.Sub,Δ,S,Atom.form,Formula.neg])
        (allBranchPoint parity p t hHist eq hEq hB hi h' z' j)
  · exact .weaken (by simp [Sequent.Sub,Δ,O,Atom.form,Formula.neg])
      (goodPoint (B:=B) (truth:=truth) p t h' z')

def parentRowFromChildren (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (h : NTerm) : StandardProof B truth [.row 0 h true,(allChildren p t h).neg,(good h p t).neg] := by
  apply StandardProof.closure _ _ _ hi
  rw [hB]
  change StandardProof B truth [.all _,(allChildren p t h).neg,(good h p t).neg]
  apply StandardProof.all _ _
  apply mergeDisj
  simp only [List.map_cons,List.map_nil,Formula.neg_rename,allChildrenRename,goodRename]
  exact parentLowerPoint parity p t hHist eq hEq hB hi (h.rename Nat.succ) (.var 0)

def reachValidClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (h c : NTerm) :
    StandardProof B truth [(relationLiteral (validPR p t) [h]).form true,
      (relationLiteral (reachPR p t) [h,c]).form false] :=
  clause [relationLiteral (validPR p t) [h]] [relationLiteral (reachPR p t) [h,c]] (by
    intro env hs
    exact ⟨_,by simp,(validAtom parity p t h env).mpr (reachValid ((reachAtom parity p t h c env).mp (hs _ (by simp))))⟩)

def parentAccessPoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (j lt eq step : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hStep : StepParity truth p step)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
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
        (allChildrenProof parity p t hHist j lt eq step hLt hEq hStep hB hi hN hj h c)
    · exact .weaken (by simp [Sequent.Sub,Γ])
        (parentRowFromChildren parity p t hHist eq hEq hB hi h)

#print axioms parentAccessPoint
end ParameterFreeReaders.Buchholz.ID.ND
