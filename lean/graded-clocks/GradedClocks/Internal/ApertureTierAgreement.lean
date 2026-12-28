import GradedClocks.Internal.ApertureTierArithmetic
import GradedClocks.Internal.ApertureOpenMatching
import GradedClocks.Internal.ApertureTierReader

/-! The closed graph sentence uses just the numerical and real binders
of the common fragment. The *proof* producing it is not so restricted:
the preceding derivation checker permits any finite source ceiling. -/
namespace Aperture.Tier.Source
open Pure.Oracle Descent Z3Source
open Bridge
open Bridge.OpenLK.Model (Shared)
open Native.Ask (Check)
open F3 (annotation)

namespace Target

theorem agreesTy {a : Fm} (h : Shared a) : ty a = annotation (Positive.ty a) := by
  induction h <;> simp_all [ty,Positive.ty,Fm.eqN,Fm.memN] <;> rfl

theorem agreesNum (v : Nat → Nat) (t : NumTm) : num v t = Formula.num v t := by
  induction t <;> simp_all [num,Formula.num]

theorem agrees {a : Fm} (h : Shared a) (g R v) :
    sem g R a v = Positive.sem g R v.nums (v.sets 0) a := by
  induction h generalizing v with
  | bot => rfl
  | eq | mem => simp [sem,memSem,eqSem,Fm.eqN,Fm.memN,agreesNum,Positive.sem] <;> rfl
  | neg _ ih => rw [sem,ih]; rfl
  | imp _ _ ih jh | and _ _ ih jh => rw [sem,ih,jh]; rfl
  | num _ ih =>
    apply congrArg (All g)
    funext i; exact ih (v.num i)
  | ex _ ih =>
    apply congrArg (Positive.Ex g R)
    funext i; exact ih (v.num i)
  | real _ ih =>
    apply congrArg (Positive.Every g R)
    funext X
    have e := ih (v.set 0 X)
    simp only [Assignment.set,dite_true] at e
    exact e

def origin : Assignment := ⟨fun _ => 0,fun _ _ _ _ => False⟩

theorem meaning (p : PR 2) (g R) :
    sem g R (Analysis.sentence p) origin =
    Positive.sem g R (fun _ => 0) (fun _ _ _ => False) (Analysis.sentence p) :=
  agrees (Shared.target p) _ _ origin

theorem later {Γ : List Ty} {i : Nat} {a : Ty} (h : Γ[i]? = some a)
    (Δ : List Ty) : (Γ++Δ)[i]? = some a := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.getElem?_append_left lt]
  exact h

def weaken {r Γ m a} : Check r Γ m a → (Δ : List Ty) → Check (max 1 r) (Γ++Δ) m a
  | .ret h, Δ => .ret (later h Δ)
  | .lam d, Δ => .lam (weaken d Δ)
  | .zero, _ => .zero
  | .succ h, Δ => .succ (later h Δ)
  | .call h k, Δ => .call (later h Δ) (later k Δ)
  | .bind l r, Δ => .bind (weaken l Δ) (weaken r Δ)
  | .recN h k q, Δ => .recN (later h Δ) (later k Δ) (later q Δ)
  | .gen (j := j) h d, Δ => .gen h (by
      rw [List.map_append]; exact weaken d (Δ.map (rename (bump j))))
  | .spec x le h d, Δ => .spec x (Nat.le_trans le (Nat.le_max_right 1 r)) h (weaken d Δ)

end Target
end Aperture.Tier.Source
