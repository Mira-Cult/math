import Lean

/-! Independent finite-kind System F + countable Ask syntax.
    Formalization candidate; no new Lean kernel replay in this lane. -/
namespace NativeLongAsk

inductive Kind where
  | star
  | arr (a b : Kind)
  deriving DecidableEq, Repr

def levelKind : Nat → Kind
  | 0 => .star
  | n+1 => .arr (levelKind n) .star

inductive Ty where
  | var (i : Nat)
  | arr (a b : Ty)
  | all (k : Kind) (b : Ty)
  | lam (k : Kind) (b : Ty)
  | app (f a : Ty)
  deriving DecidableEq, Repr

def upRen (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n + 1

def Ty.ren (f : Nat → Nat) : Ty → Ty
  | .var i => .var (f i)
  | .arr a b => .arr (a.ren f) (b.ren f)
  | .all k b => .all k (b.ren (upRen f))
  | .lam k b => .lam k (b.ren (upRen f))
  | .app u a => .app (u.ren f) (a.ren f)

def Ty.upSub (f : Nat → Ty) : Nat → Ty
  | 0 => .var 0
  | n+1 => (f n).ren (·+1)

def Ty.sub (f : Nat → Ty) : Ty → Ty
  | .var i => f i
  | .arr a b => .arr (a.sub f) (b.sub f)
  | .all k b => .all k (b.sub (Ty.upSub f))
  | .lam k b => .lam k (b.sub (Ty.upSub f))
  | .app u a => .app (u.sub f) (a.sub f)

def Ty.plug (b a : Ty) : Ty :=
  b.sub (fun | 0 => a | n+1 => .var n)

def CN : Ty := .all .star (.arr (.arr (.var 0) (.var 0))
  (.arr (.var 0) (.var 0)))

def Unit : Ty := .all .star (.arr (.var 0) (.var 0))

inductive Kinded : List Kind → Ty → Kind → Prop where
  | var {Δ i k} : Δ[i]? = some k → Kinded Δ (.var i) k
  | arr {Δ a b} : Kinded Δ a .star → Kinded Δ b .star →
      Kinded Δ (.arr a b) .star
  | all {Δ k b} : Kinded (k::Δ) b .star → Kinded Δ (.all k b) .star
  | lam {Δ k b l} : Kinded (k::Δ) b l → Kinded Δ (.lam k b) (.arr k l)
  | app {Δ f a k l} : Kinded Δ f (.arr k l) → Kinded Δ a k →
      Kinded Δ (.app f a) l

inductive TyStep : Ty → Ty → Prop where
  | beta (k : Kind) (b a : Ty) : TyStep (.app (.lam k b) a) (b.plug a)
  | arrL {a a' b} : TyStep a a' → TyStep (.arr a b) (.arr a' b)
  | arrR {a b b'} : TyStep b b' → TyStep (.arr a b) (.arr a b')
  | all {k b b'} : TyStep b b' → TyStep (.all k b) (.all k b')
  | lam {k b b'} : TyStep b b' → TyStep (.lam k b) (.lam k b')
  | appL {f f' a} : TyStep f f' → TyStep (.app f a) (.app f' a)
  | appR {f a a'} : TyStep a a' → TyStep (.app f a) (.app f a')

inductive TyEq : Ty → Ty → Prop where
  | refl (a : Ty) : TyEq a a
  | edge {a b} : TyStep a b → TyEq a b
  | symm {a b} : TyEq a b → TyEq b a
  | trans {a b c} : TyEq a b → TyEq b c → TyEq a c

inductive Term where
  | var (i : Nat)
  | lam (a : Ty) (b : Term)
  | app (f a : Term)
  | gen (k : Kind) (b : Term)
  | spec (f : Term) (a : Ty)
  | ask (f : Term)
  deriving DecidableEq, Repr

def Term.ren (f : Nat → Nat) : Term → Term
  | .var i => .var (f i)
  | .lam a b => .lam a (b.ren (upRen f))
  | .app u a => .app (u.ren f) (a.ren f)
  | .gen k b => .gen k (b.ren f)
  | .spec u a => .spec (u.ren f) a
  | .ask u => .ask (u.ren f)

def Term.tyRen (f : Nat → Nat) : Term → Term
  | .var i => .var i
  | .lam a b => .lam (a.ren f) (b.tyRen f)
  | .app u a => .app (u.tyRen f) (a.tyRen f)
  | .gen k b => .gen k (b.tyRen (upRen f))
  | .spec u a => .spec (u.tyRen f) (a.ren f)
  | .ask u => .ask (u.tyRen f)

def Term.tySub (f : Nat → Ty) : Term → Term
  | .var i => .var i
  | .lam a b => .lam (a.sub f) (b.tySub f)
  | .app u a => .app (u.tySub f) (a.tySub f)
  | .gen k b => .gen k (b.tySub (Ty.upSub f))
  | .spec u a => .spec (u.tySub f) (a.sub f)
  | .ask u => .ask (u.tySub f)

def Term.upSub (f : Nat → Term) : Nat → Term
  | 0 => .var 0
  | n+1 => (f n).ren (·+1)

def Term.sub (f : Nat → Term) : Term → Term
  | .var i => f i
  | .lam a b => .lam a (b.sub (Term.upSub f))
  | .app u a => .app (u.sub f) (a.sub f)
  | .gen k b => .gen k (b.sub (fun i => (f i).tyRen (·+1)))
  | .spec u a => .spec (u.sub f) a
  | .ask u => .ask (u.sub f)

def Term.plug (b a : Term) : Term :=
  b.sub (fun | 0 => a | n+1 => .var n)

def Term.tyPlug (b : Term) (a : Ty) : Term :=
  b.tySub (fun | 0 => a | n+1 => .var n)

def iterateBody : Nat → Term
  | 0 => .var 0
  | n+1 => .app (.var 1) (iterateBody n)

def numeral (n : Nat) : Term :=
  .gen .star (.lam (.arr (.var 0) (.var 0)) (.lam (.var 0) (iterateBody n)))

inductive Typed : List Kind → List Ty → Term → Ty → Prop where
  | var {Δ Γ i a} : Γ[i]? = some a → Typed Δ Γ (.var i) a
  | lam {Δ Γ a b m} : Kinded Δ a .star → Typed Δ (a::Γ) m b →
      Typed Δ Γ (.lam a m) (.arr a b)
  | app {Δ Γ f x a b} : Typed Δ Γ f (.arr a b) → Typed Δ Γ x a →
      Typed Δ Γ (.app f x) b
  | gen {Δ Γ k b m} :
      Typed (k::Δ) (Γ.map (fun a => a.ren (·+1))) m b →
      Typed Δ Γ (.gen k m) (.all k b)
  | spec {Δ Γ f k b a} : Typed Δ Γ f (.all k b) → Kinded Δ a k →
      Typed Δ Γ (.spec f a) (b.plug a)
  | ask {Δ Γ f a} : Typed Δ Γ f (.arr CN a) → Typed Δ Γ (.ask f) a
  | conv {Δ Γ m a b} : Typed Δ Γ m a → TyEq a b → Kinded Δ b .star →
      Typed Δ Γ m b

inductive Step : Term → Term → Prop where
  | beta (a : Ty) (b x : Term) : Step (.app (.lam a b) x) (b.plug x)
  | typeBeta (k : Kind) (b : Term) (a : Ty) :
      Step (.spec (.gen k b) a) (b.tyPlug a)
  | reply (f : Term) (n : Nat) : Step (.ask f) (.app f (numeral n))
  | lam {a b b'} : Step b b' → Step (.lam a b) (.lam a b')
  | appL {f f' a} : Step f f' → Step (.app f a) (.app f' a)
  | appR {f a a'} : Step a a' → Step (.app f a) (.app f a')
  | gen {k b b'} : Step b b' → Step (.gen k b) (.gen k b')
  | spec {f f' a} : Step f f' → Step (.spec f a) (.spec f' a)
  | ask {f f'} : Step f f' → Step (.ask f) (.ask f')

inductive Value : Term → Prop where
  | lam (a : Ty) (b : Term) : Value (.lam a b)
  | gen (k : Kind) (b : Term) : Value (.gen k b)

inductive Selected : Term → Option Nat → Term → Prop where
  | beta {a b x} : Value x → Selected (.app (.lam a b) x) none (b.plug x)
  | typeBeta (k : Kind) (b : Term) (a : Ty) :
      Selected (.spec (.gen k b) a) none (b.tyPlug a)
  | reply {f} (n : Nat) : Value f → Selected (.ask f) (some n) (.app f (numeral n))
  | appL {f f' a o} : Selected f o f' → Selected (.app f a) o (.app f' a)
  | appR {f a a' o} : Value f → Selected a o a' → Selected (.app f a) o (.app f a')
  | spec {f f' a o} : Selected f o f' → Selected (.spec f a) o (.spec f' a)
  | ask {f f' o} : Selected f o f' → Selected (.ask f) o (.ask f')

theorem Selected.inside {t o u} (h : Selected t o u) : Step t u := by
  induction h with
  | beta _ => exact .beta _ _ _
  | typeBeta k b a => exact .typeBeta k b a
  | reply n _ => exact .reply _ n
  | appL _ ih => exact .appL ih
  | appR _ _ ih => exact .appR ih
  | spec _ ih => exact .spec ih
  | ask _ ih => exact .ask ih

end NativeLongAsk

