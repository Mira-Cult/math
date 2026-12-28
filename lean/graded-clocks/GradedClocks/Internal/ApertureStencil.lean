import GradedClocks.Internal.ApertureTyping

/-! Explicit-ρ target skeleton. Each seal retains the live shape marked
for its own binder. A skip weakens a term by one term slot, generating
no runtime instruction. Type binders never add a term slot. -/
namespace Aperture.Factor
open Width Aperture.Pure

def forkWire : Raw.Wire → Raw.Wire → Raw.Wire
  | .blank, .blank => .blank
  | u, v => .arr u v

def pairWire : Raw.Wire → Raw.Wire
  | .blank => .blank
  | u => .pair u

def stencil : Live → Raw.Wire
  | .atom b m => if m then .hit b else .blank
  | .arr a b => forkWire (stencil a) (stencil b)
  | .all a => pairWire (stencil a)

theorem stencilHeight (x : Live) : (stencil x).height ≤ weight x := by
  induction x with
  | atom b m => cases m <;> exact Nat.le_refl _
  | arr a b i j =>
    rw [stencil,weight]
    unfold forkWire
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (by omega)
  | all a i =>
    rw [stencil,weight]
    unfold pairWire
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ i

inductive P where
  | var (i : Nat)
  | lam (b : P)
  | app (f a : P)
  | z
  | q (k : P)
  | gen (operator : Bool) (body : P)
  | replay (f : P)
  | inst (f : P) (body : Live)
  | skip (f : P)

def label : P → T
  | .var i => .var i
  | .lam b => .lam (label b)
  | .app f a => .app (label f) (label a)
  | .z => .z
  | .q k => .q (label k)
  | .gen _ b | .replay b | .inst b _ => label b
  | .skip b => Pure.shift (label b)

def erase (r : Nat → Nat) (outside : Nat) : P → Raw.Prog
  | .var i => .var (r i)
  | .lam b => .bind (erase (liftRen r) (outside+1) b)
  | .app f a => .feed (erase r outside f) (erase r outside a)
  | .z => .var outside
  | .q k => .feed (.var outside) (erase r outside k)
  | .gen _ b => .bind (erase r outside b)
  | .replay b => .replay (erase r outside b)
  | .inst b x => .seal (erase r outside b) (stencil x)
  | .skip b => erase (r ∘ Nat.succ) outside b

def Good (rs : List Row) : P → Prop
  | .var _ | .z => True
  | .lam b | .q b | .gen _ b | .replay b | .skip b => Good rs b
  | .app f a => Good rs f ∧ Good rs a
  | .inst b x => Good rs b ∧ ∃ y, Annotation rs y ∧ weight x ≤ weight y

theorem covered {rs p} (h : Good rs p) (r outside) : Covered rs (erase r outside p) := by
  induction p generalizing r outside with
  | var | z => exact .var _
  | lam _ ih | gen _ _ ih => exact .bind (ih h _ _)
  | app _ _ ih jh => exact .feed (ih h.1 _ _) (jh h.2 _ _)
  | q _ ih => exact .feed (.var _) (ih h _ _)
  | replay _ ih => exact .replay (ih h _ _)
  | inst _ x ih =>
    obtain ⟨g,y,e,b⟩ := h
    exact .seal (ih g _ _) e (Nat.le_trans (stencilHeight x) b)
  | skip _ ih => exact ih h _ _

-- Only ordinary leaves, or positive leaves under a fresh proper binder,
-- are marked. Clear incidental marks when embedding an independent shape.
def clear : Live → Live
  | .atom b _ => .atom b false
  | .arr a b => .arr (clear a) (clear b)
  | .all u => .all (clear u)

theorem clearWeight (x) : weight (clear x) = weight x := by
  induction x <;> simp_all [clear,weight]

theorem clearWire (x) : stencil (clear x) = .blank := by
  induction x <;> simp_all [clear,stencil,forkWire,pairWire]

def ident := P.lam (.var 0)
def comp (g f : P) := P.lam (.app (.skip g) (.app (.skip f) (.var 0)))

-- The Boolean is false in the forward direction and true in reverse.
abbrev Maps := Bool → P

def arrMap (f g : P) := P.lam (.lam
  (.app (.skip (.skip g)) (.app (.var 1) (.app (.skip (.skip f)) (.var 0)))))

def allMap (op : Bool) (f : P) :=
  P.lam (.gen op (.app (.skip f) (.replay (.var 0))))

def lift3 (f : P) := P.skip (.skip (.skip f))

-- λh. ΛY. λl r. h[Y] (l ∘ u) (v ∘ r)
def neutral (u v : P) := P.lam (.gen false (.lam (.lam
  (.app (.app (.replay (.var 2)) (comp (.var 1) (lift3 u))) (comp (lift3 v) (.var 0))))))

-- Transport a proper variable through a source type. An operator at
-- this stage is always fixed, even if its argument depends on x.
def transport (d : Maps) : Ty → Maps
  | .var m, b => if m then d b else ident
  | .arr u v, b => arrMap (transport d u (!b)) (transport d v b)
  | .all op u, b => allMap op (transport d u b)
  | .app _ u, b => neutral (transport d u b) (transport d u (!b))

-- The body of the general specialization h[E]. D is independent of
-- the fresh formal and its entire stencil therefore vanishes.
def activeBody (a u : Ty) : Live :=
  let D := clear (replace true (star a) (star u))
  let X := Live.atom false true
  .arr (.arr D X) (.arr (.arr X D) (star a))

def forward (a u : Ty) (d : Maps) :=
  P.lam (.app (.app (.inst (.var 0) (activeBody a u)) (.skip (d false))) (.skip (d true)))

def changeMaps (d : Maps) : Maps :=
  fun b => if b then comp (lift3 (d false)) (.var 0) else comp (.var 1) (lift3 (d true))

def reverse (a : Ty) (d : Maps) :=
  P.lam (.gen false (.lam (.lam (.app (transport (changeMaps d) a false) (.var 2)))))

def adapter (a : Ty) : Ty → Maps
  | .var _, _ => ident
  | .arr u v, b => arrMap (adapter a u (!b)) (adapter a v b)
  | .all op u, b => allMap op (adapter a u b)
  | .app false u, b => neutral (adapter a u b) (adapter a u (!b))
  | .app true u, false => forward a u (adapter a u)
  | .app true u, true => reverse a (adapter a u)

def specialize (s : Specialization) (p : P) :=
  let h := P.inst p (star s.body)
  if s.operator then P.app (adapter s.arg s.body false) h else h

def factor {Γ m a} : Deriv Γ m a → P
  | @Deriv.var _ i _ _ => .var i
  | .lam b => .lam (factor b)
  | .app f a => .app (factor f) (factor a)
  | .z => .z
  | .q k => .q (factor k)
  | @Deriv.gen _ op _ _ b => .gen op (factor b)
  | @Deriv.spec _ _ u x h => specialize (Syntax.specializeAt u x).row (factor h)

end Aperture.Factor
