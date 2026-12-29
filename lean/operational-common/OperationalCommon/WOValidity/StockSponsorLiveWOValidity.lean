import OperationalCommon.WONormal.StockSponsorLiveWONormal
import OperationalCommon.WORounds.StockSponsorLiveWORounds
import FiniteOrderAnalysis.Internal.ApertureChecked


/-!
**Search terms** · full-set soundness of every focused normal proof.
The ground rule is justified separately by its finite admission.
The numeral rule uses standard first-order quantification.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Dialogue

open Model (holds add substFm term)
open Batch (Oracle)
open Names (numeral)

variable {k : Nat} {p : PR 2} {t u : Tree Nat} {D : Ctx} {q : Z3Source.Seq}
  {a : Fm} {U V : Rounds.InputSet}


theorem num (v : Formula.Val) (n : Nat) : Formula.num v (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem inst (ρ : Model.Env) {s : SortTy} {w : Tm} (a : Fm) (h : Tm.has D s w = true) :
    holds ρ (a.subst s 0 w) ↔ holds (Model.bind ρ s (term ρ s w)) a := by
  apply substFm
  simp only [Tm.has,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2

theorem atNumber (ρ : Model.Env) (a : Fm) (n : Nat) :
    holds ρ (a.subst .nat 0 (.num (numeral n))) ↔ holds (Model.bind ρ .nat n) a := by
  rw [substFm ρ .nat 0 a (.num (numeral n)) rfl]
  change holds (Model.bind ρ .nat (Formula.num (ρ .nat) (numeral n))) a ↔ _
  rw [num]

theorem valid (d : Normal k D q t) : Model.Valid q := by
  induction d with
  | refute h e =>
    obtain ⟨q,z⟩ := ground h _ _ _ e
    exact Model.sound z
  | unfocusL h _ ih =>
    intro ρ l r
    exact ih ρ ((Model.insert h).mp l) r
  | @allL _ s a w _ _ _ _ _ ok _ ih =>
    intro ρ l r
    obtain ⟨g,z⟩ := add.mp l
    exact ih ρ (add.mpr ⟨(inst ρ a ok).mpr (g _),z⟩) r
  | @exR _ s a w _ _ _ _ ok _ ih =>
    intro ρ l r
    obtain ⟨g,z⟩ := add.mp r
    exact ih ρ l (add.mpr ⟨fun u => g ⟨term ρ s w,(inst ρ a ok).mp u⟩,z⟩)
  | @exLOmega _ a _ _ _ _ _ _ ih =>
    intro ρ l r
    obtain ⟨⟨x,h⟩,z⟩ := add.mp l
    exact ih x ρ (add.mpr ⟨(atNumber ρ a x).mpr h,z⟩) r
  | allR _ _ _ ih =>
    intro ρ _ r
    apply (add.mp r).1
    intro x
    apply Classical.byContradiction
    intro e
    exact ih (Model.bind ρ _ x) (by simp [Model.side]) (add.mpr ⟨e,by simp [Model.side]⟩)
  | _ => grind only [Model.Valid, = add, = holds]

theorem one {l} (d : Normal k D ⟨l,[a]⟩ t) (ρ : Model.Env)
    (h : Model.side (holds ρ) l) : holds ρ a := by
  apply Classical.byContradiction
  intro e
  exact valid d ρ h (add.mpr ⟨e,by simp [Model.side]⟩)

#print axioms valid

end Dialogue

end StockSponsor.Live.WOEditor
