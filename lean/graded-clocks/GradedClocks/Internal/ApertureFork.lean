import GradedClocks.Internal.ApertureRank

/-! Erased pure fork target. The port supplies literal Church numerals.
All variables use de Bruijn indices. A continuation context is a term
under a distinguished innermost binder, including when it ignores it. -/
namespace Aperture.Pure

inductive T where
  | var (i : Nat)
  | lam (b : T)
  | app (f a : T)
  | z
  | q (k : T)

abbrev Env := Nat → T

def extend {A : Type} (x : A) (v : Nat → A) : Nat → A
  | 0 => x
  | i+1 => v i

def liftRen (r : Nat → Nat) := extend 0 (fun i => r i + 1)

def ren (r : Nat → Nat) : T → T
  | .var i => .var (r i)
  | .lam b => .lam (ren (liftRen r) b)
  | .app f a => .app (ren r f) (ren r a)
  | .z => .z
  | .q k => .q (ren r k)

def shift := ren Nat.succ

def up (σ : Env) := extend (T.var 0) (fun i => shift (σ i))

def sub (σ : Env) : T → T
  | .var i => σ i
  | .lam b => .lam (sub (up σ) b)
  | .app f a => .app (sub σ f) (sub σ a)
  | .z => .z
  | .q k => .q (sub σ k)

def plug (b a : T) := sub (extend a T.var) b
def weaken := ren (liftRen Nat.succ)

theorem renComp (r s : Nat → Nat) (t : T) :
    ren r (ren s t) = ren (r ∘ s) t := by
  induction t generalizing r s with
  | lam b ih =>
    have eq : liftRen r ∘ liftRen s = liftRen (r ∘ s) := by funext i; cases i <;> rfl
    rw [ren,ren,ih,eq,ren]
  | _ => simp_all [ren]

theorem subRen (σ : Env) (r : Nat → Nat) (t : T) :
    sub σ (ren r t) = sub (σ ∘ r) t := by
  induction t generalizing σ r with
  | lam b ih =>
    have eq : up σ ∘ liftRen r = up (σ ∘ r) := by funext i; cases i <;> rfl
    rw [ren,sub,ih,eq,sub]
  | _ => simp_all [ren,sub]

theorem renSub (r : Nat → Nat) (σ : Env) (t : T) :
    ren r (sub σ t) = sub (ren r ∘ σ) t := by
  induction t generalizing r σ with
  | lam b ih =>
    have eq : ren (liftRen r) ∘ up σ = up (ren r ∘ σ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change ren (liftRen r) (ren Nat.succ (σ i)) = ren Nat.succ (ren r (σ i))
        rw [renComp,renComp]; rfl
    rw [sub,ren,ih,eq,sub]
  | _ => simp_all [ren,sub]

theorem subShift (σ : Env) (t : T) : sub (up σ) (shift t) = shift (sub σ t) := by
  rw [shift,subRen,renSub]
  rfl

theorem subComp (σ τ : Env) (t : T) :
    sub σ (sub τ t) = sub (sub σ ∘ τ) t := by
  induction t generalizing σ τ with
  | lam b ih =>
    have eq : sub (up σ) ∘ up τ = up (sub σ ∘ τ) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact subShift _ _
    rw [sub,sub,ih,eq,sub]
  | _ => simp_all [sub]

theorem subId (t : T) : sub T.var t = t := by
  have e : up T.var = T.var := by funext i; cases i <;> rfl
  induction t <;> simp_all [sub]

theorem dropShift (a t : T) : plug (shift t) a = t := by
  unfold plug shift
  rw [subRen]
  exact subId t

theorem subPlug (σ : Env) (b a : T) :
    sub σ (plug b a) = plug (sub (up σ) b) (sub σ a) := by
  have e : sub σ ∘ extend a T.var = sub (extend (sub σ a) T.var) ∘ up σ := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact (dropShift _ _).symm
  unfold plug
  rw [subComp,subComp,e]

theorem subWeaken (σ : Env) (b : T) :
    sub (up (up σ)) (weaken b) = weaken (sub (up σ) b) := by
  unfold weaken
  rw [subRen,renSub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change shift (shift (σ i)) = ren (liftRen Nat.succ) (shift (σ i))
    unfold shift
    rw [renComp,renComp]; rfl

theorem dropWeaken (a b : T) : sub (up (extend a T.var)) (weaken b) = b := by
  unfold weaken
  rw [subRen]
  have e : up (extend a T.var) ∘ liftRen Nat.succ = T.var := by
    funext i; cases i <;> rfl
  rw [e,subId]

def power (f base : T) : Nat → T
  | 0 => base
  | n+1 => .app f (power f base n)

def church (n : Nat) := T.lam (.lam (power (.var 1) (.var 0) n))

theorem subPower (σ f base n) :
    sub σ (power f base n) = power (sub σ f) (sub σ base) n := by
  induction n <;> simp_all [power,sub]

inductive Head : T → T → Prop where
  | beta {b a} : Head (.app (.lam b) a) (plug b a)
  | left {f g a} : Head f g → Head (.app f a) (.app g a)

inductive Sees : T → Tree Nat → Prop where
  | stop : Sees .z .leaf
  | ask {k f} : (∀ i, Sees (.app k (church i)) (f i)) → Sees (.q k) (.node f)
  | beta {u v t} : Head u v → Sees v t → Sees u t

theorem numeral {n f base x t} (h : Sees (.app (power f base n) x) t) :
    Sees (.app (.app (.app (church n) f) base) x) t := by
  apply Sees.beta (.left (.left .beta))
  unfold plug
  rw [sub,subPower]
  change Sees (.app (.app (.lam (power (shift f) (.var 0) n)) base) x) t
  apply Sees.beta (.left .beta)
  unfold plug
  rw [subPower]
  change Sees (.app (power (plug (shift f) base) base n) x) t
  rw [dropShift]
  exact h

#print axioms numeral

theorem Head.det {u v w : T} (a : Head u v) (b : Head u w) : v = w := by
  induction a generalizing w with
  | beta => cases b with
    | beta => rfl
    | left step => cases step
  | left step ih => cases b with
    | beta => cases step
    | left other => rw [ih other]

theorem Sees.unique {u t t'} (a : Sees u t) (b : Sees u t') : t = t' := by
  induction a generalizing t' with
  | stop => cases b with
    | stop => rfl
    | beta h => cases h
  | ask _ ih => cases b with
    | ask more => exact congrArg Tree.node (funext fun n => ih n (more n))
    | beta h => cases h
  | beta h _ ih => cases b with
    | stop | ask => cases h
    | beta step rest => exact ih ((h.det step).symm ▸ rest)

#print axioms Sees.unique
end Aperture.Pure
