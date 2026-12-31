import ParameterFreeReadersCoding.HistoryConfigAccess
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric HistoryCone PRSource
variable {B : Bank} {truth : Nat → List Nat → Bool}

def padOK (p : PR 3) (t : ParameterFreeReaders.Term) (lt : Nat) (z : NTerm) : Formula :=
  .disj (.arith lt [.num 0,z] false)
    (.disj ((relationLiteral (validPR p t) [z]).form true) (.row 0 z true))

def beforePad (p : PR 3) (t : ParameterFreeReaders.Term) (lt : Nat) (z : NTerm) : Formula :=
  .all (.disj (.arith lt [.var 0,z.rename Nat.succ] false) (padOK p t lt (.var 0)))

theorem beforePadRename (p : PR 3) (t : ParameterFreeReaders.Term) (lt : Nat)
    (z : NTerm) (r : Nat→Nat) : (beforePad p t lt z).rename r=beforePad p t lt (z.rename r) := by cases z <;> rfl

def padBeforePoint (p : PR 3) (t : ParameterFreeReaders.Term) (lt : Nat) (z y : NTerm) :
    StandardProof B truth [.row 0 y true,.arith lt [.num 0,y] false,
      (relationLiteral (validPR p t) [y]).form true,.arith lt [y,z] false,(beforePad p t lt z).neg] := by
  let L := Formula.arith lt [y,z] true
  let Y := Formula.row 0 y true
  let E := Formula.arith lt [.num 0,y] true
  let V := (relationLiteral (validPR p t) [y]).form true
  let Γ := [Y,E.neg,V,L.neg]
  have d : StandardProof B truth ((beforePad p t lt z).neg::Γ) := by
    unfold beforePad
    apply StandardProof.ex _ _ y
    have he : ((Formula.disj (.arith lt [.var 0,z.rename Nat.succ] false) (padOK p t lt (.var 0))).neg).at y =
        .conj L (.conj E (.conj V.neg Y.neg)) := by cases z <;> cases y <;> rfl
    rw [he]
    apply StandardProof.conj
    · exact .weaken (by simp [Sequent.Sub,Γ]) (.identity L)
    · apply StandardProof.conj
      · exact .weaken (by simp [Sequent.Sub,Γ]) (.identity E)
      · apply StandardProof.conj
        · exact .weaken (by simp [Sequent.Sub,Γ,V,Formula.neg_neg]) (.identity V.neg)
        · exact .weaken (by simp [Sequent.Sub,Γ,Y,Formula.neg_neg]) (.identity Y.neg)
  exact .weaken (by simp [Sequent.Sub,Γ,L,Y,E,V,Formula.neg]) d

theorem padArithmetic (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (z y : NTerm) (env : Nat → Nat)
    (hp : (Atom.mk lt [.num 0,z]).holds truth env)
    (hr : (Atom.mk 0 [y,z]).holds truth env)
    (hv : ¬(relationLiteral (validPR p t) [z]).holds truth env) :
    0<y.eval env ∧ ¬HistoryCone.valid p t (y.eval env) ∧ y.eval env<z.eval env :=
  invalidPredecessor ((hLt 0 _).mp hp) (fun h=>hv ((validAtom parity p t z env).mpr h))
    ((hHist _ _).mp hr)

def padPredecessor (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (z y : NTerm) :
    StandardProof B truth [.row 0 y true,.arith 0 [y,z] false,(beforePad p t lt z).neg,
      .arith lt [.num 0,z] false,(relationLiteral (validPR p t) [z]).form true] := by
  let PZ : Atom := ⟨lt,[.num 0,z]⟩
  let R : Atom := ⟨0,[y,z]⟩
  let VZ := relationLiteral (validPR p t) [z]
  let PY : Atom := ⟨lt,[.num 0,y]⟩
  let VY := relationLiteral (validPR p t) [y]
  let L : Atom := ⟨lt,[y,z]⟩
  let Γ := [Formula.row 0 y true,R.form false,(beforePad p t lt z).neg,PZ.form false,VZ.form true]
  change StandardProof B truth Γ
  apply StandardProof.cut Γ (PY.form true)
  · have d := clause (B:=B) (truth:=truth) [VZ,PY] [PZ,R] (by
      intro env hs
      classical
      by_cases hv : VZ.holds truth env
      · exact ⟨VZ,by simp,hv⟩
      · exact ⟨PY,by simp,(hLt 0 _).mpr (padArithmetic parity p t hHist lt hLt z y env
          (hs PZ (by simp)) (hs R (by simp)) hv).1⟩)
    exact .weaken (by simp [Sequent.Sub,Γ]) d
  · apply StandardProof.cut _ (VY.form false)
    · have d := clause (B:=B) (truth:=truth) [VZ] [PZ,R,VY] (by
        intro env hs
        classical
        by_cases hv : VZ.holds truth env
        · exact ⟨VZ,by simp,hv⟩
        · exact False.elim ((padArithmetic parity p t hHist lt hLt z y env
            (hs PZ (by simp)) (hs R (by simp)) hv).2.1
              ((validAtom parity p t y env).mp (hs VY (by simp)))))
      exact .weaken (by simp [Sequent.Sub,Γ]) d
    · apply StandardProof.cut _ (L.form true)
      · have d := clause (B:=B) (truth:=truth) [VZ,L] [PZ,R] (by
          intro env hs
          classical
          by_cases hv : VZ.holds truth env
          · exact ⟨VZ,by simp,hv⟩
          · exact ⟨L,by simp,(hLt _ _).mpr (padArithmetic parity p t hHist lt hLt z y env
              (hs PZ (by simp)) (hs R (by simp)) hv).2.2⟩)
        exact .weaken (by simp [Sequent.Sub,Γ]) d
      · exact .weaken (by simp [Sequent.Sub,Γ,L,PY,VY,Atom.form,Formula.neg])
          (padBeforePoint (B:=B) (truth:=truth) p t lt z y)

def padStep (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (z : NTerm) : StandardProof B truth [padOK p t lt z,(beforePad p t lt z).neg] := by
  unfold padOK
  apply StandardProof.disjunction
  let V := (relationLiteral (validPR p t) [z]).form true
  let P := Formula.row 0 z true
  let E := Formula.arith lt [.num 0,z] false
  let Γ := [E,V,P,(beforePad p t lt z).neg]
  -- move inner disjunction to head and then close the history row
  have d : StandardProof B truth (Formula.disj V P::E::(beforePad p t lt z).neg::[]) := by
    apply StandardProof.disjunction
    have d' : StandardProof B truth (P::V::E::(beforePad p t lt z).neg::[]) := by
      apply StandardProof.closure _ _ _ hi
      rw [hB]
      apply StandardProof.all _ _
      apply mergeDisj
      simp only [List.map_cons,List.map_nil,Formula.neg_rename,beforePadRename]
      have h₁ : (Formula.row 0 (.var 0) true).subst (subLift (argSub z))=.row 0 (.var 0) true := rfl
      have h₂ : (Formula.arith 0 [.var 0,.var 1] false).subst (subLift (argSub z))=.arith 0 [.var 0,z.rename Nat.succ] false := rfl
      rw [h₁,h₂]
      unfold V E
      rw [relationRename]
      exact .weaken (by simp [Sequent.Sub,Formula.rename,NTerm.rename])
        (padPredecessor parity p t hHist lt hLt (z.rename Nat.succ) (.var 0))
    exact .weaken (by simp [Sequent.Sub]) d'
  exact .weaken (by simp [Sequent.Sub,V,P,E]) d

theorem padClosureFormula (p : PR 3) (t : ParameterFreeReaders.Term) (j lt : Nat)
    (hN : B.operator j=accessibilityOperatorAt j lt) :
    (B.closureFailure j (padOK p t lt (.var 0))).neg =
      .all (.disj (beforePad p t lt (.var 0)).neg (padOK p t lt (.var 0))) := by
  rw [Bank.closureFailure,hN]
  simp only [accessibilityOperatorAt,Formula.replace,Formula.neg,Formula.neg_neg,↓reduceIte]
  rw [←Formula.shiftParams,Formula.shiftParams_at_var]
  rfl

def padAll (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (j lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (z : NTerm) : StandardProof B truth [padOK p t lt z] := by
  let F := padOK p t lt (.var 0)
  have he : F.at z=padOK p t lt z := by cases z <;> rfl
  have d : StandardProof B truth [(B.closureFailure j F).neg] := by
    rw [padClosureFormula p t j lt hN]
    apply StandardProof.all [] _
    exact mergeDisj _ _ _ (padStep parity p t hHist lt hLt hB hi (.var 0))
  apply StandardProof.cut _ (.row j z true)
  · exact .weaken (by simp [Sequent.Sub]) (natAccAllAt (truth:=truth) j lt eq hN hj hLt hEq z)
  · apply StandardProof.cut _ (B.closureFailure j F)
    · have q := StandardProof.least (B:=B) (truth:=truth) j F z hj
      rw [he] at q
      exact .weaken (by simp [Sequent.Sub,Formula.neg]) q
    · exact .weaken (by simp [Sequent.Sub]) d

def padPoint (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (j lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (z : NTerm) : StandardProof B truth [.row 0 z true,.arith lt [.num 0,z] false,
      (relationLiteral (validPR p t) [z]).form true] := by
  let E := Formula.arith lt [.num 0,z] false
  let V := (relationLiteral (validPR p t) [z]).form true
  let P := Formula.row 0 z true
  apply StandardProof.cut _ (padOK p t lt z)
  · exact .weaken (by simp [Sequent.Sub]) (padAll parity p t hHist j lt eq hLt hEq hB hi hN hj z)
  · change StandardProof B truth (.conj E.neg (.conj V.neg P.neg)::P::E::V::[])
    exact .conj _ _ _
      (.weaken (by simp [Sequent.Sub,Formula.neg_neg]) (.identity E.neg))
      (.conj _ _ _
        (.weaken (by simp [Sequent.Sub,Formula.neg_neg]) (.identity V.neg))
        (.weaken (by simp [Sequent.Sub,Formula.neg_neg]) (.identity P.neg)))

#print axioms padPoint
end ParameterFreeReaders.Buchholz.ID.ND
