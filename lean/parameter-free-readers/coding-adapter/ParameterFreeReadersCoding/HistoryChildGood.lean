import ParameterFreeReadersCoding.HistoryBranchSource
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat → List Nat → Bool}

def splitInputs (p : PR 3) (t : ParameterFreeReaders.Term) (h i w z j : NTerm) : List Atom :=
  [relationLiteral (validPR p t) [h],relationLiteral (validPR p t) [w],
    graphLiteral childPR [h,i] w,relationLiteral (outsidePR p t) [w,z],
    graphLiteral firstLabelPR [h,z] j]

theorem splitInputsCorrect (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (h i w z j : NTerm) (env : Nat → Nat)
    (hall : ∀ a∈splitInputs p t h i w z j,a.holds truth env) :
    outside p t (h.eval env) (z.eval env) ∨
      (branch p t (h.eval env) (z.eval env) (j.eval env) ∧ j.eval env<i.eval env) := by
  have hvh := (validAtom parity p t h env).mp (hall _ (by simp [splitInputs]))
  have hvw := (validAtom parity p t w env).mp (hall _ (by simp [splitInputs]))
  have hg := (childAtom parity h i w env).mp (hall _ (by simp [splitInputs]))
  have ho := (outsideAtom parity p t w z env).mp (hall _ (by simp [splitInputs]))
  have hj := (labelAtom parity h z j env).mp (hall _ (by simp [splitInputs]))
  rw [hg] at hvw ho
  rw [hj]
  exact childOutsideSplit hvh hvw ho

def splitLtClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (h i w z j : NTerm) :
    StandardProof B truth ((relationLiteral (outsidePR p t) [h,z]).form true ::
      Formula.arith lt [j,i] true :: (splitInputs p t h i w z j).map (fun a=>a.form false)) :=
  clause [relationLiteral (outsidePR p t) [h,z],⟨lt,[j,i]⟩] (splitInputs p t h i w z j) (by
    intro env hs
    rcases splitInputsCorrect parity p t h i w z j env hs with he|he
    · exact ⟨_,by simp,(outsideAtom parity p t h z env).mpr he⟩
    · exact ⟨⟨lt,[j,i]⟩,by simp,(hLt _ _).mpr he.2⟩)

def splitBranchClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (h i w z j : NTerm) :
    StandardProof B truth ((relationLiteral (outsidePR p t) [h,z]).form true ::
      (relationLiteral (branchPR p t) [h,z,j]).form true :: (splitInputs p t h i w z j).map (fun a=>a.form false)) :=
  clause [relationLiteral (outsidePR p t) [h,z],relationLiteral (branchPR p t) [h,z,j]]
    (splitInputs p t h i w z j) (by
      intro env hs
      rcases splitInputsCorrect parity p t h i w z j env hs with he|he
      · exact ⟨_,by simp,(outsideAtom parity p t h z env).mpr he⟩
      · exact ⟨_,by simp,(branchAtom parity p t h z j env).mpr he.1⟩)

def childOutsideContext (p : PR 3) (t : ParameterFreeReaders.Term) (lt : Nat) (h i w : NTerm) : Sequent :=
  [(good h p t).neg,(beforeChildren p t lt h i).neg,
    (relationLiteral (validPR p t) [h]).form false,(relationLiteral (validPR p t) [w]).form false,
    (graphLiteral childPR [h,i] w).form false]

theorem childOutsideContextRename (p : PR 3) (t : ParameterFreeReaders.Term) (lt : Nat)
    (h i w : NTerm) (r : Nat→Nat) :
    (childOutsideContext p t lt h i w).map (Formula.rename r)=
      childOutsideContext p t lt (h.rename r) (i.rename r) (w.rename r) := by
  simp only [childOutsideContext,List.map_cons,List.map_nil,Formula.neg_rename,goodRename,beforeRename,
    relationRename,graphFormRename]

/-- Outsiders below a child are accessible once parent's outsiders
and the earlier child roots are accessible. The first differing
label is bound using actual primitive recursive graph totality. -/
def childOutsidePoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (h i w z : NTerm) :
    StandardProof B truth (.row 0 z true::(relationLiteral (outsidePR p t) [w,z]).form false::
      childOutsideContext p t lt h i w) := by
  let Γ := Formula.row 0 z true::(relationLiteral (outsidePR p t) [w,z]).form false::childOutsideContext p t lt h i w
  change StandardProof B truth Γ
  apply bindGraphClosed firstLabelPR [h,z] Γ (prGraphTotal parity firstLabelPR [h,z] rfl)
  let h' := h.rename Nat.succ
  let i' := i.rename Nat.succ
  let w' := w.rename Nat.succ
  let z' := z.rename Nat.succ
  let j := NTerm.var 0
  let J := graphLiteral firstLabelPR [h',z'] j
  let O := relationLiteral (outsidePR p t) [h',z']
  let L : Atom := ⟨lt,[j,i']⟩
  let S := relationLiteral (branchPR p t) [h',z',j]
  let Δ := J.form false::Formula.row 0 z' true::(relationLiteral (outsidePR p t) [w',z']).form false::
    childOutsideContext p t lt h' i' w'
  have he : (graphAtom firstLabelPR ([h,z].map (NTerm.rename Nat.succ)) j).neg::
      Γ.map (Formula.rename Nat.succ)=Δ := by
    simp only [Γ,Δ,List.map_cons,List.map_nil,relationRename,childOutsideContextRename]
    rfl
  rw [he]
  apply StandardProof.cut Δ (O.form true)
  · apply StandardProof.cut _ (L.form true)
    · exact .weaken (by simp [Sequent.Sub,Δ,O,L,J,splitInputs,childOutsideContext,Atom.form])
        (splitLtClause parity p t lt hLt h' i' w' z' j)
    · apply StandardProof.cut _ (S.form true)
      · exact .weaken (by simp [Sequent.Sub,Δ,O,S,J,splitInputs,childOutsideContext])
          (splitBranchClause parity p t h' i' w' z' j)
      · exact .weaken (by simp [Sequent.Sub,Δ,S,L,childOutsideContext,Atom.form,Formula.neg])
          (earlierBranchPoint parity p t hHist lt eq hEq hB hi h' z' i' j)
  · exact .weaken (by simp [Sequent.Sub,Δ,O,childOutsideContext,Atom.form,Formula.neg])
      (goodPoint (B:=B) (truth:=truth) p t h' z')

def childGood (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (h i w : NTerm) :
    StandardProof B truth (good w p t::childOutsideContext p t lt h i w) := by
  unfold good
  apply StandardProof.all _ _
  apply mergeDisj
  rw [childOutsideContextRename]
  exact childOutsidePoint parity p t hHist lt eq hLt hEq hB hi
    (h.rename Nat.succ) (i.rename Nat.succ) (w.rename Nat.succ) (.var 0)

#print axioms childOutsidePoint
#print axioms childGood
end ParameterFreeReaders.Buchholz.ID.ND
