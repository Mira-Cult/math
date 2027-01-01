import GradedClocks.Internal.ApertureGradedSafe
set_option autoImplicit false
namespace Aperture.Graded.RoleContext

inductive RoleCode where
 | empty
 | ground
 | safe (environment : List RoleCode)
 deriving Repr
abbrev Ctx := List RoleCode

def row (G : Ctx) (i : Nat) : RoleCode := G[i]?.getD .empty
def outside : Ctx := [.ground]

def Match (G D : Ctx) (m : Link) (r : Bool) : Prop :=
  ∀ i j, m.get r 0 i=some j → row G i=row D j
structure Compat (G D : Ctx) (m : Link) (r : Bool) : Prop where
 fw : Match G D m r
 bw : Match D G m (!r)

theorem Compat.flip {G D : Ctx} {m : Link} {r : Bool} (h : Compat G D m r) :
    Compat D G m (!r) := ⟨h.bw,by simpa using h.fw⟩

@[simp] theorem row_zero (G : Ctx) (X : RoleCode) : row (X::G) 0=X := rfl
@[simp] theorem row_succ (G : Ctx) (X : RoleCode) (i : Nat) : row (X::G) (i+1)=row G i := rfl

theorem Compat.lift {G D : Ctx} {m : Link} {r : Bool} (h : Compat G D m r)
    (X : RoleCode) : Compat (X::G) (X::D) (.lift none m) r := by
  constructor
  · intro i j e
    cases i with
    | zero => simp [Link.get] at e; subst j; rfl
    | succ i =>
      simp [Link.get] at e
      obtain ⟨q,hq,rfl⟩:=e
      exact h.fw i q hq
  · intro i j e
    cases i with
    | zero => simp [Link.get] at e; subst j; rfl
    | succ i =>
      simp [Link.get] at e
      obtain ⟨q,hq,rfl⟩:=e
      exact h.bw i q hq

theorem shiftCompat {G D : Ctx} (n : Nat) (e : ∀ i,row G i=row D (i+n)) :
    Compat G D (.shift n) false := by
  constructor
  · intro i j h; simp [Link.get] at h; subst j; exact e i
  · intro i j h; simp [Link.get] at h
    obtain ⟨hi,rfl⟩:=h
    rw [e,Nat.sub_add_cancel (by omega)]

inductive Scope (T : Ctx) : Nat → Ctx → Ctx → Prop
 | base : Scope T 0 (.safe T::T) T
 | ext {z : Nat} {G D : Ctx} (p : Scope T z G D) (X : RoleCode) :
     Scope T (z+1) (X::G) (X::D)

theorem Scope.atPivot {T : Ctx} {z : Nat} {G D : Ctx} (p : Scope T z G D) :
    row G z=.safe T := by induction p <;> first | rfl | assumption

theorem Scope.insert {T : Ctx} {z : Nat} {G D : Ctx} (p : Scope T z G D) :
    Compat T D (.shift z) false := by
  apply shiftCompat; intro i
  induction p with
  | base => rfl
  | ext p X ih => exact ih

theorem Scope.blank {T : Ctx} {z : Nat} {G D : Ctx} (p : Scope T z G D) :
    Compat D G (gap z) false := by
  induction p with
  | base => exact shiftCompat 1 fun _=>rfl
  | ext p X ih => exact ih.lift X

theorem replayCompat (G : Ctx) : Compat G (row G 0::G) (gap 1) false := by
  cases G with
  | nil =>
    constructor <;> intro i j h <;> cases i <;> cases j <;> rfl
  | cons X G =>
    exact (shiftCompat 1 (G:=G) (D:=X::G) fun _=>rfl).lift X

def side (r : Bool) (G D : Ctx) : Ctx := if r then D else G
theorem sideFlip (r : Bool) (G D : Ctx) : side (!r) G D=side r D G := by cases r <;> rfl

#print axioms Scope.insert
#print axioms Scope.blank
#print axioms replayCompat
end Aperture.Graded.RoleContext
