import GradedClocks.Internal.ApertureTierAlias

/-! One active family at a time. A direct specialization may insert
an arbitrary type. Each *active* family head must receive a named
argument. Unrelated applications are left completely unrestricted. -/
namespace Aperture.Tier.Alias
open Scan

def head : Ty → Nat
  | .var i | .app _ i _ => i
  | _ => 0

theorem headLong (k i : Nat) : head (long k i) = i := by cases k <;> rfl

def direct (j : Nat) : Nat → Ty → Bool
  | _, .ground | _, .var _ => true
  | c, .arr u v => direct j c u && direct j c v
  | c, .all k u => direct j (raised j c k) u
  | c, .app k f u => if j = k+1 ∧ c = f then decide (u = long k (head u))
      else direct j (localCut j c k) u

variable {j c : Nat} {u a : Ty}

theorem simple (k f i : Nat) : direct j c (.app k f (long k i)) = true := by
  induction k generalizing c f i with
  | zero => rw [direct,headLong]; split <;> simp [long,direct]
  | succ k ih =>
    rw [direct,headLong]
    split
    · simp
    · rw [long]; exact ih i 0

theorem activation (k c i : Nat) (a : Ty) :
    inst (k+1) c a (.app k c (long k i)) = rename (replace k 0 i) a := by
  rw [applyInst]
  simp only [true_and,ite_true,plugAt,untouched _ _ _ _ _ (Nat.lt_succ_self k)]
  exact resolved k 0 i _

/-- The root already charges the full substitution tree, including all
discarded same-grade requests and the lower call at each active head. -/
theorem noHidden (h : direct j c u = true) (a : Ty) : scan j c a u = cost j c a u := by
  induction u generalizing c a with
  | ground | var => cases j <;> rfl
  | arr u v l r =>
    rw [direct,Bool.and_eq_true] at h
    rw [scanArr,l h.1,r h.2]
    simp only [cost,instArr,ht]
    omega
  | all k u ih =>
    rw [direct] at h
    rw [scanAll,ih h]
    simp only [cost,instAll,ht,ht_operand]
    omega
  | app k f u ih =>
    rw [direct] at h
    split at h
    · rename_i e
      obtain ⟨rfl,rfl⟩ := e
      replace h := of_decide_eq_true h
      generalize head u = i at h
      subst u
      rw [scanApp]
      simp only [true_and,ite_true,lowerScan,untouched _ _ _ _ _ (Nat.lt_succ_self k),exactScan]
      have p := short (j := k+1) (k := k) (by omega) (localCut (k+1) c k) i (argOperand (k+1) a k)
        (H := max (ht a) (5*k)) (by rw [ht_argOperand]; omega) (by omega)
      unfold Req at p
      simp only [cost,activation,ht_rename,ht,height]
      omega
    · rename_i e
      rw [scanApp]
      simp only [e,ite_false,ih h,cost,applyInst,ht,ht_argOperand]
      omega

theorem allowance (h : direct j c u = true) (a : Ty) :
    ht (inst j c a u) ≤ ht u + (ht a - 5*j) := by
  induction u generalizing c a with
  | ground => cases j <;> exact Nat.zero_le _
  | var i =>
    cases j with
    | zero => simp only [inst,splice,ht,ite_true]; split <;> simp [ht]
    | succ k => exact Nat.zero_le _
  | arr u v l r =>
    rw [direct,Bool.and_eq_true] at h
    rw [instArr,ht,ht]
    have := l h.1 a
    have := r h.2 a
    omega
  | all k u ih =>
    rw [direct] at h
    rw [instAll,ht,ht]
    have p := ih h (operand j k a)
    rw [ht_operand] at p
    omega
  | app k f u ih =>
    rw [direct] at h
    split at h
    · rename_i e
      obtain ⟨rfl,rfl⟩ := e
      replace h := of_decide_eq_true h
      generalize head u = i at h
      subst u
      rw [activation,ht_rename,ht,height]
      omega
    · rename_i e
      simp only [applyInst,e,ite_false,ht]
      have p := ih h (argOperand j a k)
      rw [ht_argOperand] at p
      omega

theorem directBound (h : direct j c u = true) (a : Ty) :
    scan j c a u ≤ max (ht a) (ht u + (ht a - 5*j)) := by
  rw [noHidden h,cost]
  have := allowance h a
  omega

end Aperture.Tier.Alias

namespace Aperture.Tier.Alias
open Scan

/-- Either side may certify the specialization. A named operand is safe
under an arbitrary body; a direct body is safe for an arbitrary operand. -/
def simpleAt (j c : Nat) (a u : Ty) : Bool :=
  decide (a = long j (head a)) || direct j c u

theorem namedAt (j c i : Nat) (u : Ty) : simpleAt j c (long j i) u = true := by
  simp [simpleAt,headLong]

theorem directAt {j c : Nat} {u : Ty} (h : direct j c u = true) (a : Ty) :
    simpleAt j c a u = true := by simp [simpleAt,h]

theorem properAt (c : Nat) (a u : Ty) : simpleAt 0 c a u = true := by
  apply directAt
  induction u generalizing c <;> simp_all [direct]

def bill (j : Nat) (a u : Ty) := max (ht a) (ht u + (ht a - 5*j))

theorem funded {j c : Nat} {a u : Ty} (h : simpleAt j c a u = true) :
    scan j c a u = cost j c a u ∧ scan j c a u ≤ bill j a u ∧
      bill j a u ≤ 2 * max (ht a) (ht u) := by
  have l : bill j a u ≤ 2 * max (ht a) (ht u) := by unfold bill; omega
  rw [simpleAt,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h|h
  · generalize head a = i at h
    subst a
    rw [exactScan,cost,inPlace,bill,height,Nat.sub_self,Nat.add_zero,Nat.max_self]
    exact ⟨rfl,Nat.le_refl _,by omega⟩
  · exact ⟨noHidden h a,directBound h a,l⟩

/-- No growth when replacing at most the height of the named socket. -/
theorem level {j c : Nat} {a u : Ty} (h : simpleAt j c a u = true) (ha : ht a ≤ 5*j) :
    scan j c a u = max (ht a) (ht u) := by
  have e := (funded h).2.1
  have z := Req.bounds (j := j) (c := c) (a := a) (u := u) (Nat.le_refl _)
  unfold bill at e
  omega

end Aperture.Tier.Alias

namespace Aperture.Tier.Alias

/-- Insert one empty slot in the j-th name space. Under a binder of
that grade the hole moves; all other grades keep their own slots. -/
def gap (j c : Nat) : Rename := fun l i => if j = l ∧ c ≤ i then i+1 else i

theorem gapZero (j : Nat) : gap j 0 = bump j := by
  funext k i; simp [gap,bump]

theorem gapLift (j c k : Nat) : lift (gap j c) k = gap j (raised j c k) := by
  funext l i
  by_cases p : k = l
  · subst k
    by_cases q : j = l
    · subst j
      cases i <;> simp [lift,up,gap,raised]
      split <;> rfl
    · cases i <;> simp [lift,up,gap,raised,q]
  · by_cases q : j = l
    · subst j; simp [lift,gap,raised,p,Ne.symm p]
    · simp [lift,gap,p,q]

theorem gapArg (j c k : Nat) : under (gap j c) k = gap j (localCut j c k) := by
  cases k with
  | zero => rfl
  | succ k => exact gapLift _ _ _

theorem missing (j c i : Nat) : c ≠ gap j c j i := by
  simp only [gap,true_and]
  split <;> omega

theorem shiftedBack (j c i : Nat) : lower c (gap j c j i) = i := by
  simp only [gap,true_and,lower]
  split <;> split <;> omega

theorem drop (j c : Nat) (a u : Ty) : inst j c a (rename (gap j c) u) = u := by
  induction u generalizing c a with
  | ground => cases j <;> rfl
  | var i =>
    cases j with
    | zero => simp [rename,inst,splice,missing,shiftedBack]
    | succ j => simp [rename,inst,splice,gap]
  | arr _ _ ih iq => rw [rename,Scan.instArr,ih,iq]
  | all k _ ih => rw [rename,Scan.instAll,gapLift,ih]
  | app k f _ ih =>
    rw [rename,applyInst,gapArg]
    simp only [ih]
    by_cases e : j = k+1
    · subst j; simp [missing,shiftedBack]
    · simp [gap,e]

theorem fresh (j c : Nat) (u : Ty) : direct j c (rename (gap j c) u) = true := by
  induction u generalizing c with
  | ground | var => rfl
  | arr _ _ ih iq => simp [direct,rename,ih,iq]
  | all k _ ih => rw [rename,direct,gapLift,ih]
  | app k f _ ih =>
    rw [rename,direct,gapArg]
    by_cases e : j = k+1
    · subst j; simp [missing,ih]
    · simp [e,ih]

theorem unused (j c : Nat) (a u : Ty) :
    Scan.scan j c a (rename (gap j c) u) = max (Scan.ht a) (Scan.ht u) := by
  rw [noHidden (fresh j c u),Scan.cost,drop,Scan.ht_rename,Nat.max_self]

end Aperture.Tier.Alias
