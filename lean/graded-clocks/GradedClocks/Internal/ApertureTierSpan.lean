import GradedClocks.Internal.ApertureTierCharge

/-! Encoding does not require moving the source scan to a higher tower.
Reader and CPS wrappers add only application-free side branches. -/
namespace Aperture.Tier.Native.Ask
open Scan
open Meter (weight)

def enc (a : Ty) := V (write a)

theorem encInst (j c : Nat) (a u : Ty) :
    enc (inst j c a u) = inst j c (enc a) (enc u) := by
  unfold enc V write; rw [encodeInst,encodeInst]

theorem encOperand (j k : Nat) (a : Ty) :
    enc (operand j k a) = operand j k (enc a) := by
  unfold enc V write; rw [encodeOperand,encodeOperand]

theorem encArg (j k : Nat) (a : Ty) :
    enc (argOperand j a k) = argOperand j (enc a) k := by
  unfold enc V write; rw [encodeArg,encodeArg]

def Span (x y : Nat) : Prop := x ≤ y ∧ y ≤ 8*x+15

theorem Span.join {p q r s : Nat} (w : Span p q) (v : Span r s) :
    Span (max p r) (max q s) := by unfold Span at *; omega

theorem side (a : Ty) : Span (ht a) (ht (enc a)) := by
  unfold Span
  change _ ≤ height a ∧ height a ≤ _
  induction a with
  | ground => decide
  | var => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | all k u ih =>
    change ht _ ≤ height u + 1 ∧ height u + 1 ≤ _
    rw [ht]; omega
  | app k f u ih =>
    change ht _ ≤ height u + 5 ∧ height u + 5 ≤ _
    rw [ht]; omega
  | arr u v l r =>
    have w : height (.arr u v) = max (height u + 1) (max (height v) 15 + 8) :=
      Meter.wtW (write u) (write v)
    rw [w,ht]
    omega

theorem transfer (j c : Nat) (a u : Ty) :
    Span (cost j c a u) (cost j c (enc a) (enc u)) := by
  unfold cost
  rw [←encInst]
  exact (side a).join ((side u).join (side _))

/-- No positive application exists in a fixed side type. -/
inductive Quiet : Ty → Prop
  | ground : Quiet .ground
  | var (i) : Quiet (.var i)
  | all {u} (j : Nat) : Quiet u → Quiet (.all j u)
  | arr {u v} : Quiet u → Quiet v → Quiet (.arr u v)

variable {u v a : Ty} {j c k : Nat}
theorem pairs : max (cost j c a u) (cost j c a v) ≤ cost j c a (.arr u v) := by
  simp only [cost,instArr,ht,Nat.max_le]
  repeat' constructor <;> omega

theorem underAll :
    cost j (raised j c k) (operand j k a) u ≤ cost j c a (.all k u) := by
  simp only [cost,instAll,ht,ht_operand,Nat.max_le]
  repeat' constructor <;> omega

theorem Quiet.silent (q : Quiet u) (j c : Nat) (a : Ty) :
    scan j c a u = cost j c a u := by
  induction q generalizing c a with
  | ground | var => cases j <;> rfl
  | all k h i => rw [scanAll,i,Nat.max_eq_left underAll]
  | arr _ _ l r => rw [scanArr,l,r,Nat.max_eq_left pairs]

/-- A protected hole under arrows, with no specialization case of its own. -/
inductive Socket (b : Ty) : Ty → Prop
  | base : Socket b b
  | left {u v : Ty} : Socket b u → Quiet v → Socket b (.arr u v)
  | right {u v : Ty} : Quiet u → Socket b v → Socket b (.arr u v)

theorem Socket.projection {b} (q : Socket b u) (j c : Nat) (a : Ty) :
    scan j c a u = max (cost j c a u) (scan j c a b) := by
  induction q with
  | base =>
    symm
    have e := Req.bounds (j := j) (c := c) (a := a) (u := b) (Nat.le_refl _)
    exact Nat.max_eq_right (Nat.max_le.mpr ⟨e.1,Nat.max_le.mpr e.2⟩)
  | @left u v h t i =>
    rw [scanArr,i,t.silent]
    have e := pairs (j := j) (c := c) (a := a) (u := u) (v := v)
    omega
  | @right u v h t i =>
    rw [scanArr,h.silent,i]
    have e := pairs (j := j) (c := c) (a := a) (u := u) (v := v)
    omega

theorem Quiet.exit (q : Quiet u) : Quiet (C u) := .arr (.arr q .ground) .ground
theorem Quiet.arrow (p : Quiet u) (q : Quiet v) : Quiet (.arr u (C v)) := .arr p q.exit
theorem Quiet.num : Quiet (V N) :=
  .all 0 (.arrow (.arrow (.var _) (.var _)) (.arrow (.var _) (.var _)))

theorem Socket.exit {b} (q : Socket b u) : Socket b (C u) := .left (.left q .ground) .ground
theorem wrapper (u : Ty) : Socket (enc u) (C (V (M (write u)))) := by
  have z := Quiet.num
  have i := z.arrow z
  have n := z.arrow i
  exact .exit (.right z (.exit (.left (.left .base n.exit) i.exit)))

theorem scanEncodedArrow (j c : Nat) (a u v : Ty) :
    scan j c a (enc (.arr u v)) =
      max (cost j c a (enc (.arr u v))) (max (scan j c a (enc u)) (scan j c a (enc v))) := by
  have w := wrapper v
  let r := C (V (M (write v)))
  change scan j c a (.arr (enc u) r) =
    max (cost j c a (.arr (enc u) r)) (max _ _)
  rw [scanArr,show scan j c a r = _ from w.projection j c a]
  have h := pairs (j := j) (c := c) (a := a) (u := enc u) (v := r)
  dsimp only [r] at h ⊢
  omega

theorem gradeStep (j : Nat)
    (lo : ∀ a u, Span (lowerScan j a u) (lowerScan j (enc a) (enc u)))
    (c : Nat) (a u : Ty) : Span (scan j c a u) (scan j c (enc a) (enc u)) := by
  induction u generalizing a c with
  | ground =>
    rw [show scan j c (enc a) (enc .ground) = _ from Quiet.num.silent j c (enc a)]
    have e := transfer j c a .ground
    cases j <;> exact e
  | var i =>
    have e := transfer j c a (.var i)
    cases j <;> exact e
  | arr u v l r =>
    rw [scanArr,scanEncodedArrow]
    exact (transfer _ _ _ _).join ((l _ _).join (r _ _))
  | all k u i =>
    rw [scanAll,show enc (.all k u) = .all k (enc u) by rfl,scanAll,←encOperand]
    exact (transfer j c a (.all k u)).join (i _ _)
  | app k f u i =>
    rw [scanApp,show enc (.app k f u) = .app k f (enc u) by rfl,scanApp]
    simp only [←encArg,←encInst]
    apply (transfer j c a (.app k f u)).join
    apply (i _ _).join
    split
    · exact lo _ _
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

theorem scanSpan (j c : Nat) (a u : Ty) :
    Span (scan j c a u) (scan j c (enc a) (enc u)) := by
  induction j generalizing c a u with
  | zero => exact gradeStep 0 (fun _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩) _ _ _
  | succ j ih => exact gradeStep (j+1) (fun _ _ => ih 0 _ _) _ _ _

end Aperture.Tier.Native.Ask
