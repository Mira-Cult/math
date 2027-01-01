import GradedClocks.Internal.ApertureTierBudget

/-! Closed-interface restriction: Scope. -/


set_option autoImplicit false
namespace Aperture.Graded.Scope
open Tier Tier.Factor
variable {i j k n : Nat} {u v a b : Ty}

/-- Free addresses of colour zero. A ground port is not a type
parameter. Higher-colour types are separately excluded. -/
def uses : Nat → Ty → Bool
  | _, .ground => false
  | i, .var j => i == j
  | i, .arr a b => uses i a || uses i b
  | i, .all _ a => uses (i+1) a
  | _, .app .. => false

/-- Number of in-scope variable slots, restarting at a quantifier. -/
def check : Nat → Ty → Bool
  | _, .ground => true
  | n, .var i => decide (i < n)
  | n, .arr a b => check n a && check n b
  | _, .all j a => j == 0 && check 1 a
  | _, .app .. => false

def degree : Ty → Nat
  | .ground | .var _ | .app .. => 0
  | .arr a b => max (degree a) (degree b)
  | .all _ a => degree a + 1

theorem bounded (h : check n a) (w : n ≤ i) : uses i a = false := by
  induction a generalizing i n with
  | ground => rfl
  | var j =>
    simp only [check,decide_eq_true_eq] at h
    simp [uses,show i ≠ j by omega]
  | arr a b p q =>
    simp only [check,Bool.and_eq_true] at h
    simp [uses,p h.1 w,q h.2 w]
  | all j a p =>
    simp only [check,Bool.and_eq_true] at h
    exact p h.2 (Nat.le_add_left ..)
  | app => rfl

theorem room (h : check n a) (w : n ≤ i) : check i a := by
  induction a with
  | var j =>
    simp only [check,decide_eq_true_eq] at *
    omega
  | arr a b p q =>
    simp only [check,Bool.and_eq_true] at *
    exact ⟨p h.1,q h.2⟩
  | _ => exact h

def touches : Cut → Bool
  | .blank => false
  | .hit _ => true
  | .arr u v => touches u || touches v
  | .all u => touches u

theorem reflects (h : check n a) (i : Nat) : touches (mark 0 i a) = uses i a := by
  induction a generalizing i n with
  | ground => rfl
  | var j => by_cases e : i = j <;> simp [mark,touches,uses,e]
  | arr a b p q =>
    simp only [check,Bool.and_eq_true] at h
    simp [mark,touches,uses,p h.1,q h.2]
  | all j a p =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1,mark,touches,uses]
    exact p h.2 _
  | app => contradiction

def shielded : Cut → Bool
  | .blank | .hit _ => true
  | .arr u v => shielded u && shielded v
  | .all u => !(touches u)

/-- A seal for a parameter-free interface can use paired wires.
Once under a pair the active slot is never hit. -/
theorem covered (h : check n a) (i : Nat) : shielded (mark 0 i a) := by
  induction a generalizing i n with
  | ground => rfl
  | var j => rw [mark]; split <;> rfl
  | arr a b p q =>
    simp only [check,Bool.and_eq_true] at h
    simp [mark,shielded,p h.1,q h.2]
  | all j a _ =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1,mark,shielded,reflects h.2,bounded h.2 (show 1 ≤ raised 0 i 0 from Nat.succ_pos i)]
    rfl
  | app => contradiction

#print axioms bounded
#print axioms reflects
#print axioms covered

end Aperture.Graded.Scope


set_option autoImplicit false
namespace Aperture.Graded.Scope
open Tier Tier.Factor
variable {i j k n : Nat} {u v a b : Ty}

theorem boundEq {r : Rename} (h : check n a) (e : ∀ i < n, r 0 i = i) :
    rename r a = a := by
  induction a generalizing r n with
  | ground => rfl
  | var i =>
    simp only [check,decide_eq_true_eq] at h
    rw [rename,e i h]
  | arr a b p q =>
    simp only [check,Bool.and_eq_true] at h
    rw [rename,p h.1 e,q h.2 e]
  | all j a p =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1,rename,p h.2]
    intro i le
    obtain rfl : i = 0 := by omega
    rfl
  | app => contradiction

theorem shift {r : Rename} (h : check n a) (e : ∀ i < n, r 0 i < k) :
    check k (rename r a) ∧ degree (rename r a) = degree a := by
  induction a generalizing r n k with
  | ground => exact ⟨rfl,rfl⟩
  | var i =>
    simp only [check,decide_eq_true_eq] at h
    simp [rename,degree,check,e i h]
  | arr a b p q =>
    simp only [check,Bool.and_eq_true] at h
    obtain ⟨u,v⟩ := p h.1 e
    obtain ⟨x,y⟩ := q h.2 e
    simp [rename,degree,check,u,x,v,y]
  | all j a p =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at h
    have b : rename (lift r 0) a = a := by
      apply boundEq h.2
      intro i l
      obtain rfl : i = 0 := by omega
      rfl
    simp [rename,degree,check,h.1,h.2,b]
  | app => contradiction

theorem underSeal (h : check n a) (q : n ≤ i) (b : Ty) :
    inst 0 i b a = a := by
  induction a generalizing i n b with
  | ground => rfl
  | var j =>
    simp only [check,decide_eq_true_eq] at h
    simp [Live.instVar,lower,show i ≠ j by omega,show ¬i < j by omega]
  | arr a b p t =>
    simp only [check,Bool.and_eq_true] at h
    rw [Live.instArr,p h.1 q,t h.2 q]
  | all j a p =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1,Live.instAll,p h.2 (show 1 ≤ raised 0 i 0 from Nat.succ_pos i)]
  | app => contradiction

theorem instantiate (h : check 1 a) (u : check n b) :
    check n (inst 0 0 b a) ∧ degree (inst 0 0 b a) ≤ max (degree a) (degree b) := by
  induction a with
  | ground => exact ⟨rfl,Nat.le_max_left ..⟩
  | var i =>
    simp only [check,decide_eq_true_eq] at h
    obtain rfl : i = 0 := by omega
    exact ⟨u,Nat.le_max_right ..⟩
  | arr a b p q =>
    simp only [check,Bool.and_eq_true] at h
    obtain ⟨s,v⟩ := p h.1
    obtain ⟨t,w⟩ := q h.2
    rw [Live.instArr,check,degree,degree]
    exact ⟨by rw [s,t]; rfl,by omega⟩
  | all j a _ =>
    have h' : check 0 (.all j a) := h
    rw [underSeal h' (Nat.le_refl _)]
    exact ⟨h',Nat.le_max_left ..⟩
  | app => contradiction

#print axioms shift
#print axioms underSeal
#print axioms instantiate

end Aperture.Graded.Scope


set_option autoImplicit false
namespace Aperture.Graded.Scope
open Tier Tier.Factor
variable {i j k n : Nat} {u v a b : Ty}

/-- Predicate on the usual de Bruijn supports. At each universal
node separately require every free address of its body to be 0. -/
def isolated : Ty → Prop
  | .ground | .var _ => True
  | .arr a b => isolated a ∧ isolated b
  | .all j a => j = 0 ∧ isolated a ∧ ∀ i, uses (i+1) a = false
  | .app .. => False

theorem localTest (a : Ty) {n : Nat} (h : check n a) : isolated a := by
  induction a generalizing n with
  | ground | var => exact True.intro
  | arr a b p q =>
    simp only [check,Bool.and_eq_true] at h
    exact ⟨p h.1,q h.2⟩
  | all j a p =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨h.1,p h.2,fun _ => bounded h.2 (Nat.succ_pos _)⟩
  | app => contradiction

theorem iffIsolation (a : Ty) (n : Nat) :
    check n a = true ↔ isolated a ∧ ∀ i, n ≤ i → uses i a = false := by
  refine ⟨fun h => ⟨localTest a h,fun _ => bounded h⟩,?_⟩
  induction a generalizing n with
  | ground => exact fun _ => rfl
  | var i =>
    rintro ⟨_,u⟩
    have t : i < n := Nat.lt_of_not_le fun d => by simpa [uses] using u i d
    simp [check,t]
  | arr a b p q =>
    rintro ⟨⟨x,y⟩,u⟩
    have v (i) (l : n ≤ i) : uses i a = false ∧ uses i b = false := by
      have h := u i l
      cases e : uses i a <;> cases f : uses i b <;> simp_all only [uses,
        Bool.false_or,Bool.true_or,eq_self,and_self,Bool.true_eq_false]
    rw [check,p n ⟨x,fun i l => (v i l).1⟩,q n ⟨y,fun i l => (v i l).2⟩]
    rfl
  | all j a p =>
    rintro ⟨⟨rfl,t,u⟩,_⟩
    have k : check 1 a := p 1 ⟨t,fun i l => by
      cases i with
      | zero => contradiction
      | succ i => exact u i⟩
    simp [check,k]
  | app => exact fun h => False.elim h.1

#print axioms iffIsolation

end Aperture.Graded.Scope
