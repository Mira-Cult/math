import NativeCompRelation
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem canonTyShape (z : X) (h : Canon .ty z) :
    (∃ i, z = varN i) ∨
    (∃ a b, Canon .ty a ∧ Canon .ty b ∧ z = ctor2 a b 1) ∨
    (∃ a b, Canon .kind a ∧ Canon .ty b ∧ z = ctor2 a b 2) ∨
    (∃ a b, Canon .kind a ∧ Canon .ty b ∧ z = ctor2 a b 3) ∨
    (∃ a b, Canon .ty a ∧ Canon .ty b ∧ z = ctor2 a b 4) := by
  obtain ⟨p,hp,hp'⟩ := (flagPattern .ty z).mp h
  simp [synPatterns] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · left
    change parity z ≠ Z ∧ parity (l z) = Z ∧ r z = dbl (lit 0) at hp'
    refine ⟨half (l z),?_⟩
    rcases parityHalves (l z) with ⟨_,he⟩|⟨hodd,_⟩
    · have e := oddFork z hp'.1
      rw [he,hp'.2.2] at e
      unfold varN
      change z = forkN (dbl (half (l z))) Z
      exact e.trans (congrArg (forkN (dbl (half (l z)))) (by change dbl (Z:X) = Z; unfold dbl; rw [addZ]))
    · exact False.elim (Equations.nz _ (hodd.symm.trans hp'.2.1))
  · right; left
    refine ⟨l z,l (r z),hp'.2.1,hp'.2.2.2.1,?_⟩
    calc
      z = forkN (l z) (r z) := oddFork z hp'.1
      _ = forkN (l z) (forkN (l (r z)) (r (r z))) := congrArg (forkN (l z)) (oddFork (r z) hp'.2.2.1)
      _ = _ := by rw [show r (r z) = dbl (lit 1) from hp'.2.2.2.2]; rfl
  · right; right; left
    refine ⟨l z,l (r z),hp'.2.1,hp'.2.2.2.1,?_⟩
    calc
      z = forkN (l z) (r z) := oddFork z hp'.1
      _ = forkN (l z) (forkN (l (r z)) (r (r z))) := congrArg (forkN (l z)) (oddFork (r z) hp'.2.2.1)
      _ = _ := by rw [show r (r z) = dbl (lit 2) from hp'.2.2.2.2]; rfl
  · right; right; right; left
    refine ⟨l z,l (r z),hp'.2.1,hp'.2.2.2.1,?_⟩
    calc
      z = forkN (l z) (r z) := oddFork z hp'.1
      _ = forkN (l z) (forkN (l (r z)) (r (r z))) := congrArg (forkN (l z)) (oddFork (r z) hp'.2.2.1)
      _ = _ := by rw [show r (r z) = dbl (lit 3) from hp'.2.2.2.2]; rfl
  · right; right; right; right
    refine ⟨l z,l (r z),hp'.2.1,hp'.2.2.2.1,?_⟩
    calc
      z = forkN (l z) (r z) := oddFork z hp'.1
      _ = forkN (l z) (forkN (l (r z)) (r (r z))) := congrArg (forkN (l z)) (oddFork (r z) hp'.2.2.1)
      _ = _ := by rw [show r (r z) = dbl (lit 4) from hp'.2.2.2.2]; rfl

theorem ctor2Tag (a b : X) (k : Nat) : tagN (ctor2 a b k) = lit k := by unfold ctor2 ctor1; rw [binaryTag]
theorem ctor2Left (a b : X) (k : Nat) : l (ctor2 a b k) = a := by unfold ctor2; rw [leftFork]
theorem ctor2Right (a b : X) (k : Nat) : l (r (ctor2 a b k)) = b := by unfold ctor2 ctor1; rw [rightFork,leftFork]

theorem ctor2ChildrenLess (a b : X) (k : Nat) : a <ₚ ctor2 a b k ∧ b <ₚ ctor2 a b k := by
  have h : parity (ctor2 a b k) ≠ Z := by unfold ctor2; rw [forkN_eq,parityOdd]; exact Equations.nz _
  have hr : parity (ctor1 b k) ≠ Z := by unfold ctor1; rw [forkN_eq,parityOdd]; exact Equations.nz _
  obtain ⟨ha,hb⟩ := oddChildrenLess _ h
  rw [ctor2Left] at ha
  have hbr := (oddChildrenLess _ hr).1
  unfold ctor1 at hbr
  rw [leftFork] at hbr
  unfold ctor2 at hb
  rw [rightFork] at hb
  exact ⟨ha,leTrans hbr (leTrans (leStep _) hb)⟩

theorem canonTyVarFields (t : X) (h : Canon .ty t) (ht : tagN t = lit 0) :
    t = varN (half (l t)) := by
  rcases canonTyShape t h with ⟨i,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩
  all_goals rw [e] at ht ⊢
  all_goals try
    rw [ctor2Tag] at ht
    have eq := litInj ht
    omega
  rw [varIndex]

theorem canonTyBinaryFields (t : X) (h : Canon .ty t) (k : Nat)
    (ht : tagN t = lit k) (hk : k=1 ∨ k=4) :
    Canon .ty (l t) ∧ Canon .ty (l (r t)) ∧ t = ctor2 (l t) (l (r t)) k := by
  rcases canonTyShape t h with ⟨i,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩
  · rw [e,varTag] at ht
    have eq := litInj (a:=0) ht
    omega
  all_goals rw [e,ctor2Tag] at ht
  all_goals have eq := litInj ht
  all_goals try omega
  all_goals rw [e,ctor2Left,ctor2Right,← eq]
  all_goals exact ⟨ha,hb,rfl⟩

theorem canonTyBinderFields (t : X) (h : Canon .ty t) (k : Nat)
    (ht : tagN t = lit k) (hk : k=2 ∨ k=3) :
    Canon .kind (l t) ∧ Canon .ty (l (r t)) ∧ t = ctor2 (l t) (l (r t)) k := by
  rcases canonTyShape t h with ⟨i,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩|⟨a,b,ha,hb,e⟩
  · rw [e,varTag] at ht
    have eq := litInj (a:=0) ht
    omega
  all_goals rw [e,ctor2Tag] at ht
  all_goals have eq := litInj ht
  all_goals try omega
  all_goals rw [e,ctor2Left,ctor2Right,← eq]
  all_goals exact ⟨ha,hb,rfl⟩

#print axioms canonTyShape
#print axioms canonTyBinderFields
end NativeLongAsk.FinitePlan.Numeric
