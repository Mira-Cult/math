import GradedClocks.Internal.ApertureTierDirect
import GradedClocks.Internal.ApertureTierOracle

/-! A certificate computed on the input typing, before erasure or
translation. Each specialization has an η-long operand, or else all
active occurrences in its body are applied to named variables. -/
namespace Aperture.Tier.Native.Ask
open Pure.Oracle (E)
variable {g : Nat}

def simple : {Γ : List Ty} → {m : E} → {a : Ty} → Check g Γ m a → Bool
  | _, _, _, .lam p | _, _, _, .gen _ p => simple p
  | _, _, _, .bind p q => simple p && simple q
  | _, _, _, .spec (j := j) (a := a) x _ _ p => Alias.simpleAt j 0 x a && simple p
  | _, _, _, _ => true
end Aperture.Tier.Native.Ask

namespace Aperture.Tier.Source.Tame
open Pure.Oracle (E IsValue)

structure Check (g : Nat) (Γ : List Ty) (m : E) (a : Ty) where
  typing : Native.Ask.Check g Γ m a
  safe : Native.Ask.simple typing = true

namespace Check
variable {g : Nat}

def ret {Γ : List Ty} {i a} (h : Γ[i]? = some a) : Check g Γ (.ret i) a :=
  ⟨.ret h,rfl⟩
def lam {Γ m a b} (p : Check g (a::Γ) m b) : Check g Γ (.lam m) (.arr a b) :=
  ⟨.lam p.typing,p.safe⟩
def zero {Γ} : Check g Γ .zero .ground := ⟨.zero,rfl⟩
def succ {Γ : List Ty} {i} (h : Γ[i]? = some .ground) : Check g Γ (.succ i) .ground :=
  ⟨.succ h,rfl⟩
def call {Γ : List Ty} {i j a b} (h : Γ[i]? = some (.arr a b)) (l : Γ[j]? = some a) :
    Check g Γ (.call i j) b := ⟨.call h l,rfl⟩
def bind {Γ m b a c} (p : Check g Γ m a) (q : Check g (a::Γ) b c) : Check g Γ (.bind m b) c :=
  ⟨.bind p.typing q.typing,Bool.and_eq_true_iff.mpr ⟨p.safe,q.safe⟩⟩
def recN {Γ : List Ty} {i j l a} (z : Γ[i]? = some a)
    (f : Γ[j]? = some (.arr .ground (.arr a a))) (h : Γ[l]? = some .ground) :
    Check g Γ (.recN i j l) a := ⟨.recN z f h,rfl⟩
def gen {Γ : List Ty} {j m a} (w : IsValue m)
    (p : Check g (Γ.map (rename (bump j))) m a) : Check g Γ m (.all j a) :=
  ⟨.gen w p.typing,p.safe⟩
def spec {Γ m j a} (x : Ty) (h : j ≤ g) (w : IsValue m) (p : Check g Γ m (.all j a))
    (e : Alias.simpleAt j 0 x a = true) : Check g Γ m (inst j 0 x a) :=
  ⟨.spec x h w p.typing,Bool.and_eq_true_iff.mpr ⟨e,p.safe⟩⟩
def named {Γ m j a} (i : Nat) (h : j ≤ g) (w : IsValue m) (p : Check g Γ m (.all j a)) :
    Check g Γ m (inst j 0 (Alias.long j i) a) := spec _ h w p (Alias.namedAt _ _ _ _)

end Check
end Aperture.Tier.Source.Tame
