import GradedClocks.Internal.ClockBottomStack
import GradedClocks.Internal.ClockTemplateBirth
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Aperture.Graded.RoleContext
namespace PrivateFrames

abbrev Local := BottomStack.Local

def extend (s : State Nat Nat) (k : List I) : State Nat Nat :=
 match s with
 | .blocked => .blocked
 | .run x l => .run x (l++k)

theorem pickAppend (u : List V) (a : Nat) (k l : List I) :
 pick u a (k++l)=extend (pick u a k) l := by
 unfold pick
 split <;> rfl

theorem hitAppend (d z c : Nat) (r : Bool) (x : V) (k l : List I) :
 hit d z r c x (k++l)=extend (hit d z r c x k) l := by
 unfold hit
 repeat' first | split | rfl

theorem stepAppend (R : Rules Nat Nat) (x : V) (k l : List I) (a : Nat) (o : I)
 (hl : Local o) : step R x (k++l) a o=extend (step R x k a o) l := by
 cases o with
 | launch => contradiction
 | observe => contradiction
 | ask => contradiction
 | build p u =>
   simp only [step]
   split
   · exact pickAppend _ _ _ _
   · rfl
   · rfl
   · rfl
   · rfl
 | call f =>
   cases f <;> try rfl
   rename_i h m r f
   cases h <;> rfl
 | opening =>
   cases x <;> try rfl
   · rename_i n b; cases b <;> rfl
   · rename_i h m r f; cases h <;> rfl
 | wire w z r =>
   simp only [step]
   split
   · rfl
   · exact hitAppend _ _ _ _ _ _ _
   · rfl
   · rfl
 | loop n f => cases n <;> rfl
 | _ => rfl

/-- Complete discharge of a finite local operation list, with exact
physical-step count and no inspection of the pending suffix. -/
inductive Exec : V → List I → V → Nat → Prop
 | nil (x : V) : Exec x [] x 0
 | next {x y z : V} {o : I} {k l : List I} {n : Nat} (a : Nat)
   (hl : Local o) (e : step (clock 0 4) x [] a o=.run y l)
   (h : Exec y (l++k) z n) : Exec x (o::k) z (n+1)

/-- Finite prefix arriving at an actual raw-dot creation, within
the designated local operation list. -/
inductive Birth : V → List I → V → Nat → Prop
 | here (x : V) (k : List I) : Birth x (.call .dot::k) x 0
 | next {x y z : V} {o : I} {k l : List I} {n : Nat} (a : Nat)
   (hl : Local o) (e : step (clock 0 4) x [] a o=.run y l)
   (h : Birth y (l++k) z n) : Birth x (o::k) z (n+1)

theorem Exec.good {x y : V} {u : List I} {n : Nat} (h : Exec x u y n) (k : List I)
 (hg : StateGood (.run x (u++k))) : StateGood (.run y k) := by
 induction h with
 | nil => exact hg
 | @next x y z o k0 l n a hl e h ih =>
   apply ih
   have hs := stepGood x (k0++k) o a hg
   have he := stepAppend (clock 0 4) x [] (k0++k) a o hl
   simp only [List.nil_append,e,extend] at he
   rw [he] at hs
   simpa [List.append_assoc] using hs

theorem Exec.append {x y z : V} {u v : List I} {n m : Nat}
 (h : Exec x u y n) (q : Exec y v z m) : Exec x (u++v) z (n+m) := by
 induction h with
 | nil => simpa using q
 | @next x y w o k l n a hl e h ih =>
   have h' := Exec.next a hl e (k:=k++v) (by simpa [List.append_assoc] using ih q)
   simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'

theorem Exec.birthAppend {x y z : V} {u v : List I} {n m : Nat}
 (h : Exec x u y n) (q : Birth y v z m) : Birth x (u++v) z (n+m) := by
 induction h with
 | nil => simpa using q
 | @next x y w o k l n a hl e h ih =>
   have h' := Birth.next a hl e (k:=k++v) (by simpa [List.append_assoc] using ih q)
   simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'

theorem Birth.append {x z : V} {u : List I} {n : Nat}
 (h : Birth x u z n) (v : List I) : Birth x (u++v) z n := by
 induction h with
 | here => exact .here _ _
 | @next x y z o k l n a hl e h ih =>
   exact .next a hl e (by simpa [List.append_assoc] using ih)

theorem Exec.split {x z : V} {u v : List I} {n : Nat}
 (h : Exec x (u++v) z n) :
 ∃ y i j, i+j=n ∧ Exec x u y i ∧ Exec y v z j := by
 induction n generalizing x u with
 | zero =>
   cases u with
   | nil => exact ⟨x,0,0,rfl,.nil _,h⟩
   | cons o u => cases h
 | succ n ih =>
   cases u with
   | nil => exact ⟨x,0,n+1,by omega,.nil _,h⟩
   | cons o u =>
     cases h with
     | @next _ y _ _ _ l _ a hl e h =>
       have h' : Exec y (l++u++v) z n := by simpa [List.append_assoc] using h
       obtain ⟨y,i,j,hij,hi,hj⟩:=ih h'
       exact ⟨y,i+1,j,by omega,.next a hl e hi,hj⟩

theorem Birth.split {x z : V} {u v : List I} {n : Nat}
 (h : Birth x (u++v) z n) :
 (∃ i, i=n ∧ Birth x u z i) ∨
 ∃ y i j, i+j=n ∧ Exec x u y i ∧ Birth y v z j := by
 induction n generalizing x u with
 | zero =>
   cases u with
   | nil => exact .inr ⟨x,0,0,rfl,.nil _,h⟩
   | cons o u =>
     cases h
     exact .inl ⟨0,rfl,.here _ _⟩
 | succ n ih =>
   cases u with
   | nil => exact .inr ⟨x,0,n+1,by omega,.nil _,h⟩
   | cons o u =>
     cases h with
     | @next _ y _ _ _ l _ a hl e h =>
       have h' : Birth y (l++u++v) z n := by simpa [List.append_assoc] using h
       rcases ih h' with ⟨i,hi,hh⟩|⟨y,i,j,hij,hi,hj⟩
       · exact .inl ⟨i+1,by omega,.next a hl e hh⟩
       · exact .inr ⟨y,i+1,j,by omega,.next a hl e hi,hj⟩

#print axioms stepAppend
#print axioms Exec.good
#print axioms Exec.append
#print axioms Birth.split
end PrivateFrames
end Aperture.Graded.RoleContext
