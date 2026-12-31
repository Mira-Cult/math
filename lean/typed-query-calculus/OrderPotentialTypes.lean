import NativeSubstitutionLaws

/-! Type and dictionary constructors for aggregate ordinal operators.
The existing finite-kind type language is reused. The opaque order
carrier is represented by a nominated proper type variable. -/
set_option autoImplicit false
namespace NativeLongAsk
namespace OrderPotential

def dict : Kind → Ty → Ty
  | .star, t => .arr t (.arr t t)
  | .arr k l, t =>
    .all k (.arr (dict k (.var 0))
      (dict l (.app (t.ren (·+1)) (.var 0))))

def potential : Ty → Ty
  | .var i => .var i
  | .arr a b => .arr (potential a) (potential b)
  | .all k b => .all k (.arr (dict k (.var 0)) (potential b))
  | .lam k b => .lam k (potential b)
  | .app f a => .app (potential f) (potential a)

theorem kindRen {Δ Γ : List Kind} {t : Ty} {k : Kind}
    (h : Kinded Δ t k) (r : Nat → Nat)
    (hr : ∀ i l, Δ[i]? = some l → Γ[r i]? = some l) :
    Kinded Γ (t.ren r) k := by
  induction h generalizing r Γ with
  | var h => exact .var (hr _ _ h)
  | arr ha hb ia ib => exact .arr (ia r hr) (ib r hr)
  | all h ih =>
    apply Kinded.all
    apply ih
    intro i l hi
    cases i with
    | zero => simpa [upRen] using hi
    | succ i => simpa [upRen] using hr i l (by simpa using hi)
  | lam h ih =>
    apply Kinded.lam
    apply ih
    intro i l hi
    cases i with
    | zero => simpa [upRen] using hi
    | succ i => simpa [upRen] using hr i l (by simpa using hi)
  | app hf ha iff ia => exact .app (iff r hr) (ia r hr)

theorem kindWeak {Δ : List Kind} {t : Ty} {k : Kind} (h : Kinded Δ t k) (l : Kind) :
    Kinded (l::Δ) (t.ren (·+1)) k :=
  kindRen h (·+1) (fun i z hi=>by simpa using hi)

theorem dictKinded {Δ : List Kind} {t : Ty} {k : Kind} (h : Kinded Δ t k) :
    Kinded Δ (dict k t) .star := by
  induction k generalizing Δ t with
  | star => exact .arr h (.arr h h)
  | arr k l ik il =>
    apply Kinded.all
    apply Kinded.arr
    · apply ik
      exact .var rfl
    · apply il
      exact .app (kindWeak h k) (.var rfl)

theorem potentialKinded {Δ : List Kind} {t : Ty} {k : Kind} (h : Kinded Δ t k) :
    Kinded Δ (potential t) k := by
  induction h with
  | var h => exact .var h
  | arr ha hb ia ib => exact .arr ia ib
  | all h ih => exact .all (.arr (dictKinded (.var rfl)) ih)
  | lam h ih => exact .lam ih
  | app hf ha iff ia => exact .app iff ia

theorem dictRen (k : Kind) (t : Ty) (r : Nat → Nat) :
    dict k (t.ren r) = (dict k t).ren r := by
  induction k generalizing t r with
  | star => rfl
  | arr k l ik il =>
    simp only [dict, Ty.ren, ← ik, ← il, upRen]
    congr 2
    rw [Ty.ren_comp, Ty.ren_comp]
    rfl

theorem dictSub (k : Kind) (t : Ty) (f : Nat → Ty) :
    dict k (t.sub f) = (dict k t).sub f := by
  induction k generalizing t f with
  | star => rfl
  | arr k l ik il =>
    simp only [dict, Ty.sub, ← ik, ← il, Ty.upSub]
    congr 2
    rw [Ty.sub_lift]

theorem potentialRen (t : Ty) (r : Nat → Nat) :
    potential (t.ren r) = (potential t).ren r := by
  induction t generalizing r <;>
    simp [potential, Ty.ren, *, ← dictRen, upRen]

theorem potentialUpSub (f : Nat → Ty) :
    (fun i => potential (Ty.upSub f i)) = Ty.upSub (fun i => potential (f i)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact potentialRen (f i) (·+1)

theorem potentialSub (t : Ty) (f : Nat → Ty) :
    potential (t.sub f) = (potential t).sub (fun i => potential (f i)) := by
  induction t generalizing f with
  | var i => rfl
  | arr a b ia ib => simp [potential, Ty.sub, ia, ib]
  | all k b ih =>
    simp only [potential, Ty.sub, ← dictSub, ih, potentialUpSub]
    rfl
  | lam k b ih =>
    simp only [potential, Ty.sub, ih, potentialUpSub]
  | app a b ia ib => simp [potential, Ty.sub, ia, ib]

theorem potentialPlug (b a : Ty) :
    potential (b.plug a) = (potential b).plug (potential a) := by
  rw [Ty.plug, potentialSub, Ty.plug]
  congr
  funext i
  cases i <;> rfl

theorem potentialStep {a b : Ty} (h : TyStep a b) :
    TyStep (potential a) (potential b) := by
  induction h with
  | beta k b a =>
    rw [potentialPlug]
    exact .beta k (potential b) (potential a)
  | arrL h ih => exact .arrL ih
  | arrR h ih => exact .arrR ih
  | all h ih => exact .all (.arrR ih)
  | lam h ih => exact .lam ih
  | appL h ih => exact .appL ih
  | appR h ih => exact .appR ih

theorem potentialEq {a b : Ty} (h : TyEq a b) : TyEq (potential a) (potential b) := by
  induction h with
  | refl => exact .refl _
  | edge h => exact .edge (potentialStep h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

def AllowedKind (g : Nat) (k : Kind) : Prop :=
  ∃ n ≤ g, k = levelKind n

theorem allowedStar (g : Nat) : AllowedKind g .star :=
  ⟨0, Nat.zero_le g, rfl⟩

theorem allowedChildren {g : Nat} {k l : Kind} (h : AllowedKind g (.arr k l)) :
    AllowedKind g k ∧ AllowedKind g l := by
  obtain ⟨n, hn, e⟩ := h
  cases n with
  | zero => cases e
  | succ n =>
    change Kind.arr k l = Kind.arr (levelKind n) Kind.star at e
    cases e
    exact ⟨⟨n, Nat.le_trans (Nat.le_succ n) hn, rfl⟩, allowedStar g⟩

/-- The same type syntax with the finite chain of admitted kinds
required at every node, not just the root kind. -/
inductive Graded (g : Nat) : List Kind → Ty → Kind → Prop where
  | var {Δ i k} : Δ[i]? = some k → AllowedKind g k → Graded g Δ (.var i) k
  | arr {Δ a b} : Graded g Δ a .star → Graded g Δ b .star → Graded g Δ (.arr a b) .star
  | all {Δ k b} : AllowedKind g k → Graded g (k::Δ) b .star → Graded g Δ (.all k b) .star
  | lam {Δ k b l} : AllowedKind g (.arr k l) → Graded g (k::Δ) b l → Graded g Δ (.lam k b) (.arr k l)
  | app {Δ f a k l} : Graded g Δ f (.arr k l) → Graded g Δ a k → Graded g Δ (.app f a) l

theorem Graded.kinded {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind}
    (h : Graded g Δ t k) : Kinded Δ t k := by
  induction h with
  | var h _ => exact .var h
  | arr _ _ ha hb => exact .arr ha hb
  | all _ _ hb => exact .all hb
  | lam _ _ hb => exact .lam hb
  | app _ _ hf ha => exact .app hf ha

theorem Graded.allowed {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind}
    (h : Graded g Δ t k) : AllowedKind g k := by
  induction h with
  | var _ h => exact h
  | arr => exact allowedStar g
  | all => exact allowedStar g
  | lam h _ _ => exact h
  | app _ _ hf _ => exact (allowedChildren hf).2

theorem Graded.ren {g : Nat} {Δ Γ : List Kind} {t : Ty} {k : Kind}
    (h : Graded g Δ t k) (r : Nat → Nat)
    (hr : ∀ i l, Δ[i]? = some l → Γ[r i]? = some l) :
    Graded g Γ (t.ren r) k := by
  induction h generalizing r Γ with
  | var h a => exact .var (hr _ _ h) a
  | arr _ _ ia ib => exact .arr (ia r hr) (ib r hr)
  | all a _ ih =>
    apply Graded.all a
    apply ih
    intro i l hi
    cases i with
    | zero => simpa [upRen] using hi
    | succ i => simpa [upRen] using hr i l (by simpa using hi)
  | lam a _ ih =>
    apply Graded.lam a
    apply ih
    intro i l hi
    cases i with
    | zero => simpa [upRen] using hi
    | succ i => simpa [upRen] using hr i l (by simpa using hi)
  | app _ _ iff ia => exact .app (iff r hr) (ia r hr)

theorem Graded.weak {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind}
    (h : Graded g Δ t k) (l : Kind) :
    Graded g (l::Δ) (t.ren (·+1)) k :=
  h.ren (·+1) (fun i z hi=>by simpa using hi)

theorem dictGraded {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind}
    (h : Graded g Δ t k) : Graded g Δ (dict k t) .star := by
  induction k generalizing Δ t with
  | star => exact .arr h (.arr h h)
  | arr k l ik il =>
    have hk := (allowedChildren h.allowed).1
    apply Graded.all hk
    apply Graded.arr
    · exact ik (.var rfl hk)
    · exact il (.app (h.weak k) (.var rfl hk))

theorem potentialGraded {g : Nat} {Δ : List Kind} {t : Ty} {k : Kind}
    (h : Graded g Δ t k) : Graded g Δ (potential t) k := by
  induction h with
  | var h a => exact .var h a
  | arr _ _ ia ib => exact .arr ia ib
  | all a _ ih => exact .all a (.arr (dictGraded (.var rfl a)) ih)
  | lam a _ ih => exact .lam a ih
  | app _ _ iff ia => exact .app iff ia

#print axioms dictGraded
#print axioms potentialGraded
#print axioms dictKinded
#print axioms potentialKinded
#print axioms potentialSub
#print axioms potentialEq
end OrderPotential
end NativeLongAsk
