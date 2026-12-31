import ParameterFreeReadersCoding.HistoryConeLogic
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat → List Nat → Bool}

theorem goodRename (p : PR 3) (t : ParameterFreeReaders.Term) (h : NTerm) (r : Nat→Nat) :
    (good h p t).rename r=good (h.rename r) p t := by cases h <;> rfl

theorem childOKRename (p : PR 3) (t : ParameterFreeReaders.Term) (h i : NTerm) (r : Nat→Nat) :
    (childOKAt p t h i).rename r=childOKAt p t (h.rename r) (i.rename r) := by cases h <;> cases i <;> rfl

theorem beforeRename (p : PR 3) (t : ParameterFreeReaders.Term) (lt : Nat) (h i : NTerm) (r : Nat→Nat) :
    (beforeChildren p t lt h i).rename r=beforeChildren p t lt (h.rename r) (i.rename r) := by cases h <;> cases i <;> rfl

theorem arithRename (a : Atom) (b : Bool) (r : Nat→Nat) :
    (a.form b).rename r=.arith a.symbol (a.args.map (NTerm.rename r)) b := rfl

theorem relationRename {n : Nat} (p : PR n) (xs : List NTerm) (b : Bool) (r : Nat→Nat) :
    ((relationLiteral p xs).form b).rename r=(relationLiteral p (xs.map (NTerm.rename r))).form b := rfl

theorem graphFormRename {n : Nat} (p : PR n) (xs : List NTerm) (y : NTerm) (b : Bool) (r : Nat→Nat) :
    ((graphLiteral p xs y).form b).rename r=(graphLiteral p (xs.map (NTerm.rename r)) (y.rename r)).form b := rfl

def branchConeClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (h z j w : NTerm) :
    StandardProof B truth [(relationLiteral (conePR p t) [w,z]).form true,
      (relationLiteral (branchPR p t) [h,z,j]).form false,(graphLiteral childPR [h,j] w).form false] :=
  clause [relationLiteral (conePR p t) [w,z]]
    [relationLiteral (branchPR p t) [h,z,j],graphLiteral childPR [h,j] w] (by
      intro env han
      have hb := (branchAtom parity p t h z j env).mp (han _ (by simp))
      have hg := (childAtom parity h j w env).mp (han _ (by simp))
      exact ⟨_,by simp,(coneAtom parity p t w z env).mpr (by rw [hg]; exact hb)⟩)

def branchValidClause (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (h z j w : NTerm) :
    StandardProof B truth [(relationLiteral (validPR p t) [w]).form true,
      (relationLiteral (branchPR p t) [h,z,j]).form false,(graphLiteral childPR [h,j] w).form false] :=
  clause [relationLiteral (validPR p t) [w]]
    [relationLiteral (branchPR p t) [h,z,j],graphLiteral childPR [h,j] w] (by
      intro env han
      have hb := (branchAtom parity p t h z j env).mp (han _ (by simp))
      have hg := (childAtom parity h j w env).mp (han _ (by simp))
      exact ⟨_,by simp,(validAtom parity p t w env).mpr (by rw [hg]; exact hb.1)⟩)

/-- Every point in a strictly earlier branch is already accessible
when earlier valid child roots are accessible. The child code is
obtained by the literal PR graph-totality derivation. -/
def earlierBranchPoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (h z i j : NTerm) : StandardProof B truth [.row 0 z true,
      (relationLiteral (branchPR p t) [h,z,j]).form false,.arith lt [j,i] false,
      (beforeChildren p t lt h i).neg] := by
  let Γ : Sequent := [.row 0 z true,(relationLiteral (branchPR p t) [h,z,j]).form false,
    .arith lt [j,i] false,(beforeChildren p t lt h i).neg]
  change StandardProof B truth Γ
  apply bindGraphClosed childPR [h,j] Γ (prGraphTotal parity childPR [h,j] rfl)
  let h' := h.rename Nat.succ
  let z' := z.rename Nat.succ
  let i' := i.rename Nat.succ
  let j' := j.rename Nat.succ
  let w := NTerm.var 0
  let C := relationLiteral (conePR p t) [w,z']
  let V := relationLiteral (validPR p t) [w]
  let G := graphLiteral childPR [h',j'] w
  let S := relationLiteral (branchPR p t) [h',z',j']
  let L := Formula.arith lt [j',i'] false
  let D := (beforeChildren p t lt h' i').neg
  let Δ := [G.form false,.row 0 z' true,S.form false,L,D]
  have he : (graphAtom childPR ([h,j].map (NTerm.rename Nat.succ)) w).neg ::
      Γ.map (Formula.rename Nat.succ) = Δ := by
    simp only [Γ,Δ,List.map_cons,List.map_nil,relationRename,Formula.neg_rename,beforeRename]
    rfl
  rw [he]
  apply StandardProof.cut Δ (.row 0 w true)
  · apply StandardProof.cut _ (V.form true)
    · exact .weaken (by simp [Sequent.Sub,Δ,V,S,G]) (branchValidClause parity p t h' z' j' w)
    · exact .weaken (by simp [Sequent.Sub,Δ,V,G,L,D,Atom.form,Formula.neg])
        (beforeChildPoint (B:=B) (truth:=truth) p t lt h' i' j' w)
  · apply StandardProof.cut _ (C.form true)
    · exact .weaken (by simp [Sequent.Sub,Δ,C,S,G]) (branchConeClause parity p t h' z' j' w)
    · exact .weaken (by simp [Sequent.Sub,Δ,C,Atom.form,Formula.neg])
        (coneToRow parity p t hHist eq hEq hB hi w z')

#print axioms earlierBranchPoint
end ParameterFreeReaders.Buchholz.ID.ND
