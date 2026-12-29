import FiniteOrderAnalysis.Internal.ApertureTierQuick
import GradedClocks.Internal.ApertureTierTame

/-! Exact weighted charges from a direct proof typing. Each site reads
    its *written* input universal and operand. A child result either
    appears in the surrounding annotations or costs nothing extra.
    No hereditary substitution is made by the tariff itself. -/
namespace Aperture.Tier.Native.Ask.Quick
open Alias (long simpleAt)
variable {j c : Nat} {x u : Ty}

theorem encLong (k i : Nat) : enc (long k i) = long k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k h =>
    change Ty.app k i (enc (long k 0)) = _
    rw [h]; rfl

theorem encDirect (h : Alias.direct j c u = true) : Alias.direct j c (enc u) = true := by
  induction u generalizing c with
  | var | ground => rfl
  | arr u v l r =>
    rw [Alias.direct,Bool.and_eq_true] at h
    have hl := l h.1
    have hr := r h.2
    unfold enc V write at hl hr
    simp only [enc,V,write,encode,M,I,Next,C,Alias.direct,hl,hr]
    all_goals rfl
  | all k u ih =>
    rw [Alias.direct] at h
    exact ih h
  | app k f u ih =>
    rw [Alias.direct] at h
    rw [show enc (.app k f u) = Ty.app k f (enc u) from rfl,Alias.direct]
    split at h
    · rename_i e
      rw [ite_eq_left e]
      replace h := of_decide_eq_true h
      generalize Alias.head u = i at h
      subst u
      rw [encLong,Alias.headLong]; simp
    · rename_i e
      rw [ite_eq_right e]; exact ih h

theorem encSimple (h : simpleAt j c x u = true) : simpleAt j c (enc x) (enc u) = true := by
  rw [simpleAt,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h|h
  · generalize Alias.head x = i at h
    subst x; rw [encLong]; exact Alias.namedAt _ _ _ _
  · exact Alias.directAt (encDirect h) _

theorem namedScan (h : simpleAt j c x u = true) :
    scan j c x u = price j c x u := by
  rw [scanEq,priceEq]; exact (Alias.funded (encSimple h)).1


open Pure.Oracle (E)
variable {g : Nat} {Γ : List Ty} {m : E} {a : Ty}

def face (r : Bool) (a : Ty) := if r then ht a else pad a + 8

/-- Local tolls. A binder contributes only the exposed costs of its
    two sequential children; generalization and lambda pay no *extra*
    price. This is a maximum of widths, not a count of syntax nodes. -/
def tariff : {Γ : List Ty} → {m : E} → {a : Ty} → Check g Γ m a → Nat
  | _, _, _, .ret _ | _, _, _, .zero => 0
  | _, _, _, .lam d | _, _, _, .gen _ d => tariff d
  | _, _, _, .succ _ => 23
  | _, _, b, .call (a := a) _ _ => ht (.arr a b)
  | _, _, b, .bind (a := a) p q =>
      max (max (pad a + 8) (pad b + 12)) (max (tariff p) (tariff q))
  | _, _, a, .recN _ _ _ => pad a + 20
  | _, _, _, .spec (j := j) (a := u) x _ _ d =>
      max (max (ht x) (ht (.all j u))) (tariff d)

private theorem opened (r : Bool) (a : Ty) (n : Nat) :
    showAt r a (max (ht a) n) = max (face r a) n := by
  cases r
  · unfold face showAt pad; simp only [Bool.false_eq_true,ite_false]; omega
  · rfl

private theorem request (r : Bool) (a : Ty) (x b n : Nat) :
    showAt r a (max (max x (max b (ht a))) (max (b+1) n)) =
      max (face r a) (max (max x (b+1)) n) := by
  have e : max b (b+1) = b+1 := Nat.max_eq_right (Nat.le_succ _)
  rw [show max (max x (max b (ht a))) (max (b+1) n) =
        max (ht a) (max (max x (max b (b+1))) n) by ac_rfl,e,opened]

private theorem sequence (r : Bool) (a b : Ty) (l t : Nat) :
    max (max (ht a + 6) (pad b + 12))
      (max (max (face false a) l) (max (face false b) t)) =
    max (face r b) (max (max (pad a + 8) (pad b + 12)) (max l t)) := by
  have left : ht a + 6 ≤ face false a := by
    change _ ≤ max (ht a) 15 + 8; omega
  have right : face false b ≤ pad b + 12 := Nat.add_le_add_left (by decide) _
  have endAt : face r b ≤ pad b + 12 := by
    cases r
    · exact right
    · change ht b ≤ max (ht b) 15 + 12; omega
  calc
    _ = max (max (ht a + 6) (face false a))
      (max (max (pad b + 12) (face false b)) (max l t)) := by ac_rfl
    _ = max (face false a) (max (max (face r b) (pad b + 12)) (max l t)) := by
      rw [Nat.max_eq_right left,Nat.max_eq_left right,Nat.max_eq_right endAt]
    _ = max (face r b) (max (max (face false a) (pad b + 12)) (max l t)) := by ac_rfl
    _ = _ := rfl

theorem exactTariff (d : Check g Γ m a) (h : simple d = true) (r : Bool) :
    width d r = max (face r a) (tariff d) := by
  induction d generalizing r with
  | ret =>
    rw [width,tariff]
    simpa only [Nat.max_zero] using opened r _ 0
  | zero =>
    rw [width,tariff]
    simpa only [Nat.max_zero,ht] using opened r .ground 0
  | succ =>
    rw [width,tariff]
    cases r <;> rfl
  | lam d i =>
    rw [width,tariff,i h,opened,←Nat.max_assoc]
    exact congrArg (fun b => max b _) (Nat.max_eq_left (by
      cases r <;> simp only [face,pad,ht,Bool.false_eq_true,ite_true,ite_false] <;> omega))
  | gen _ d i =>
    rw [width,tariff,i h,opened,←Nat.max_assoc]
    exact congrArg (fun b => max b _) (Nat.max_eq_left (by
      cases r <;> simp only [face,pad,ht,Bool.false_eq_true,ite_true,ite_false] <;> omega))
  | call | recN =>
    rw [width,tariff]
    cases r <;> simp only [face,pad,ht,Bool.false_eq_true,ite_true,ite_false] <;> omega
  | bind p q l t =>
    rw [simple,Bool.and_eq_true] at h
    rw [width,tariff,l h.1,t h.2]; exact sequence _ _ _ _ _
  | spec x _ _ d i =>
    rw [simple,Bool.and_eq_true] at h
    rw [width,tariff,i h.2,namedScan h.1]
    exact request _ _ _ _ _

def score (d : Check g Γ m a) := max (face false a) (tariff d)

theorem exactScore (d : Check g Γ m a) (h : simple d = true) :
    score d = charge false d false :=
  (exactTariff d h false).symm.trans (exactWidth d false)

end Aperture.Tier.Native.Ask.Quick
