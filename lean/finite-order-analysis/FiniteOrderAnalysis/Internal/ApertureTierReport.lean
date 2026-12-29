import GradedClocks.Internal.ApertureTierTame
import GradedClocks.Internal.ApertureTierSourceBudget

/-! The exact source ledger for direct specializations. Read the outer
result and every supplied annotation; at a specialization, count the
whole input universal (one above the body), not its computed instance.
The outer result is essential if the last constructor itself specializes. -/
namespace Aperture.Tier.Native.Ask
open Pure.Oracle (E)
open Scan (ht)
variable {g : Nat} {Γ : List Ty} {m : E} {a : Ty}

def written (j : Nat) (x u : Ty) := max (ht x) (ht (.all j u))

def report (d : Check g Γ m a) := max (ht a) (ledger written d)

private theorem parent {h l x y : Nat} (e : x = max l y) (p : l ≤ h) :
    max h x = max h (max h y) := by
  rw [e,← Nat.max_assoc,Nat.max_eq_left p,← Nat.max_assoc,Nat.max_self]

private theorem pair {a b l r x y : Nat} (h : l = max a x) (k : r = max b y) :
    max (max a b) (max l r) = max b (max (max a b) (max x y)) := by
  rw [h,k]
  omega

private theorem request {a b c q x : Nat} (h : q = max (b+1) x) :
    max (max a (max b c)) q = max c (max (max a (b+1)) x) := by
  rw [h]; omega

theorem directCosts (d : Check g Γ m a) (ok : simple d = true) :
    live d = marked d ∧ live d = report d := by
  unfold live marked report
  induction d with
  | ret | recN | zero | succ =>
    rw [ledger,ledger,ledger]
    exact ⟨rfl,(Nat.max_self _).symm⟩
  | call =>
    rw [ledger,ledger,ledger]
    exact ⟨rfl,(Nat.max_eq_right (by rw [ht]; omega)).symm⟩
  | lam d ih | gen _ d ih =>
    obtain ⟨p,q⟩ := ih ok
    rw [ledger,ledger,ledger]
    exact ⟨congrArg _ p,parent q (by rw [ht]; omega)⟩
  | bind p q ih jh =>
    rw [simple,Bool.and_eq_true] at ok
    obtain ⟨l,u⟩ := ih ok.1
    obtain ⟨r,v⟩ := jh ok.2
    rw [ledger,ledger,ledger]
    exact ⟨by rw [l,r],pair u v⟩
  | spec x h w p ih =>
    rw [simple,Bool.and_eq_true] at ok
    obtain ⟨l,u⟩ := ih ok.2
    rw [ledger,ledger,ledger,(Alias.funded ok.1).1]
    exact ⟨congrArg _ l,request u⟩

theorem headerGap (d : Check g Γ m a) :
    max (ht a) (header d) ≤ report d ∧ report d ≤ max (ht a) (header d + 1) := by
  unfold report header
  constructor
  · apply Nat.max_le.mpr
    refine ⟨Nat.le_max_left _ _,Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
    apply convert d (usedLe d) (Nat.le_refl _) (Nat.le_refl _)
    intro j x y _ b
    rw [written,ht] at b
    omega
  · refine Nat.max_le.mpr ⟨Nat.le_max_left _ _,Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
    apply convert d (usedLe d) (Nat.le_refl _) (Nat.le_succ _)
    intro j x y _ b
    rw [written,ht]
    omega

end Aperture.Tier.Native.Ask
