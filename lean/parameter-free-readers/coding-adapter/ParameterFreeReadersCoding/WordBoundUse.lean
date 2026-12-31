import ParameterFreeReadersCoding.WordZeroCase

namespace ParameterFreeReaders.ObjectID

/-- All principal bounds, without assuming a global word order. -/
def allPrincipalBounds (S M P : Formula) : Formula :=
  .all (.imp S (boundInvariant M P))

def headBoundClause : Formula := .atom 0 [.lit 8,.var 0,.lit 0,.var 1]

def boundHeadFormula (M P : Formula) : Formula :=
  .imp (zeroGood M P).shift.shift
    (.imp (unaryAt M 2 1) (.imp headBoundClause (unaryAt P 2 1)))

theorem shiftTwiceInst (P : Formula) :
    ((P.rename (liftRen Nat.succ)).rename (liftRen Nat.succ)).inst 0 =
      unaryAt P 2 0 := by
  unfold Formula.inst unaryAt
  rw [Formula.rename_comp,Formula.rename_comp]
  congr 1
  funext i
  cases i <;> rfl

-- A single explicit argument substitution records the final call
-- at the selected head a, the empty prefix, and the original word z.
def boundHeadSub : Nat → Argument
  | 0 => .var 1
  | 1 => .lit 0
  | 2 => .var 0
  | i+3 => .var (i+2)

theorem boundHeadSubExact (M P : Formula) :
    (Formula.imp (goodAt M P 3 1)
       (.imp (unaryAt M 3 0)
         (.imp (.atom 0 [.lit 8,.var 2,.var 1,.var 0]) (unaryAt P 3 0)))).subst boundHeadSub =
      boundHeadFormula M P := by
  have hM : (unaryAt M 3 0).subst boundHeadSub=unaryAt M 2 1 := by
    apply unaryAtSubst
    · rfl
    · intro i; rfl
  have hP : (unaryAt P 3 0).subst boundHeadSub=unaryAt P 2 1 := by
    apply unaryAtSubst
    · rfl
    · intro i; rfl
  have hG : (goodAt M P 3 1).subst boundHeadSub=(zeroGood M P).shift.shift := by
    have hm : (unaryAt M 4 0).subst (liftArgSub boundHeadSub)=unaryAt M 3 0 := by
      apply unaryAtSubst
      · rfl
      · intro i; rfl
    have hp : (unaryAt P 4 0).subst (liftArgSub boundHeadSub)=unaryAt P 3 0 := by
      apply unaryAtSubst
      · rfl
      · intro i; rfl
    have hm' : (M.rename (liftRen Nat.succ)).rename (liftRen Nat.succ)=unaryAt M 3 0 := by
      unfold unaryAt
      rw [Formula.rename_comp]
      congr 1; funext i; cases i <;> rfl
    have hp' : (P.rename (liftRen Nat.succ)).rename (liftRen Nat.succ)=unaryAt P 3 0 := by
      unfold unaryAt
      rw [Formula.rename_comp]
      congr 1; funext i; cases i <;> rfl
    unfold goodAt zeroGood Formula.shift
    simp only [Formula.subst,Formula.rename,hm,hp,hm',hp']
    rfl
  unfold boundHeadFormula
  simp only [Formula.subst,hM,hP,hG]
  rfl

theorem Formula.renameAfterSubst (p : Formula) (s : Nat → Argument) (r : Nat → Nat) :
    (p.subst s).rename r=p.subst (fun i => (s i).rename r) := by
  induction p generalizing s r with
  | atom =>
    simp only [Formula.subst,Formula.rename,List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    cases a <;> rfl
  | bot => rfl
  | imp p q ip iq => simp only [Formula.subst,Formula.rename,ip,iq]
  | all p ih =>
    simp only [Formula.subst,Formula.rename,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [liftArgSub,Argument.rename_comp]
      have he : liftRen r ∘ Nat.succ=Nat.succ ∘ r := rfl
      rw [he]

def boundHeadInner (M P : Formula) : Formula :=
  .imp (goodAt M P 3 1) (.imp (unaryAt M 3 0)
    (.imp (.atom 0 [.lit 8,.var 2,.var 1,.var 0]) (unaryAt P 3 0)))

theorem boundHeadInstantiation (M P : Formula) :
    (((boundHeadInner M P).rename (liftRen (liftRen (unaryMap 2 0)))).subst
      (liftArgSub (numeralSub 0))).inst 1=boundHeadFormula M P := by
  unfold Formula.inst
  rw [Formula.substRename,Formula.renameAfterSubst]
  have he : (fun i => ((liftArgSub (numeralSub 0) ∘ liftRen (liftRen (unaryMap 2 0))) i).rename
      (instRen 1))=boundHeadSub := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
  rw [he]
  exact boundHeadSubExact M P

namespace ScopedProof

def useHeadBound {Γ S M P : _} (h : ScopedProof Γ (allPrincipalBounds S M P).shift.shift 2)
    (ha : ScopedProof Γ (unaryAt S 2 0) 2) :
    ScopedProof Γ (boundHeadFormula M P) 2 := by
  let h1 := allE 0 (by decide) h
  have he : (((Formula.imp S (boundInvariant M P)).rename (liftRen Nat.succ)).rename
    (liftRen Nat.succ)).inst 0 = unaryAt (Formula.imp S (boundInvariant M P)) 2 0 :=
      shiftTwiceInst _
  change ScopedProof Γ ((((Formula.imp S (boundInvariant M P)).rename
    (liftRen Nat.succ)).rename (liftRen Nat.succ)).inst 0) 2 at h1
  rw [he] at h1
  have h2 : ScopedProof Γ (unaryAt (boundInvariant M P) 2 0) 2 := .impE h1 ha
  have h3 : ScopedProof Γ (.all (.all ((boundHeadInner M P).rename
    (liftRen (liftRen (unaryMap 2 0)))))) 2 := h2
  let h4 := allE 1 (by decide) (allENum 0 h3)
  rw [boundHeadInstantiation] at h4
  exact h4

end ScopedProof

#print axioms shiftTwiceInst
#print axioms ScopedProof.useHeadBound
#print axioms boundHeadSubExact

end ParameterFreeReaders.ObjectID
