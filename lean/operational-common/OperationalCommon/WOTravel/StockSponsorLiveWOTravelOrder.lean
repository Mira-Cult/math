import OperationalCommon.WOTravel.StockSponsorLiveWOTravel


/-!
**Search terms** · proof-only trace, sample before each branch and at halt,
private digits common to all replies, preservation and reflection of
Kleene–Brouwer comparison for arbitrary pairs of settled paths.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open Aperture.Graded
open Aperture.Graded.Realize (Shows)
open Aperture.KB (Word)
open StockSponsor.Graph (follow Legal)
open StockSponsor.Graph.Numeric (yes)
open Aperture.Graded.Wide (literal literalOrder)

namespace Machine

variable {k g d K : Nat} {i : Target.Input k} {b : Graded.Raw.Body g d}

variable {x y : Frame g d} {o : Descent.Stream} {t u : Tree Nat}
variable {z : Frame g d} {r s : Word}

theorem silhouette (p : Placed i b K o x) (a : Settled x) :
    Shape.erase (front i o x) = Shape.path (record o x) := by
  rcases a with q|q
  · rw [(exposedHere p q).2.1]
    apply Shape.plug
    exact (Shape.waiting _ _).1.trans (Shape.waiting _ _).2
  obtain ⟨_,_,d⟩ := p.tree
  unfold front
  rw [noSite (Private.noTerminal q)]
  cases d with
  | done => exact Shape.plug i _ _ (.witness _ _ _) rfl
  | ask | privateStep => obtain ⟨_,e⟩ := q; cases e

theorem extension (u v : Word) (j : Nat) :
    KB.before (u ++ j::v) u = true ∧ KB.before u (u ++ j::v) = false := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons n u ih => simpa [KB.before] using ih

theorem Travel.ordered (a : Travel b x r y) (c : Travel b x s z)
    (p : Settled y) (q : Settled z) :
    KB.before y.word z.word = true ↔ KB.before r s = true := by
  induction a generalizing s z with
  | here =>
    cases c with
    | here => simp only [KB.irr]
    | silent v => exact False.elim (v.active p)
    | read v d =>
      obtain ⟨w,e⟩ := d.digits
      rw [e,v.digit,List.append_assoc]
      exact iff_of_eq (congrArg (· = true) (extension _ w _).2)
  | silent v _ ih =>
    cases c with
    | here => exact False.elim (v.active q)
    | silent w d =>
      cases Option.some.inj ((v.move 0).symm.trans (w.move 0))
      exact ih d p q
    | read w => exact False.elim (v.active (.inl w.active))
  | @read x y t r j v a ih =>
    cases c with
    | here =>
      obtain ⟨w,e⟩ := a.digits
      rw [e,v.digit,List.append_assoc]
      exact iff_of_eq (congrArg (· = true) (extension _ w _).1)
    | silent w => exact False.elim (w.active (.inl v.active))
    | @read _ u _ s n w d =>
      by_cases h : j = n
      · subst n
        cases Option.some.inj (v.move.symm.trans w.move)
        simpa [KB.before] using ih d p q
      obtain ⟨w₁,e₁⟩ := a.digits
      obtain ⟨w₂,e₂⟩ := d.digits
      rw [e₁,e₂,v.digit,w.digit,List.append_assoc,List.append_assoc]
      exact (Graph.siblings _ _ _ w₁ w₂ h).trans (Graph.siblings [] _ _ r s h).symm

theorem Travel.one (a : Travel b x r y) (c : Travel b x r z)
    (p : Settled y) (q : Settled z) : y = z := by
  induction a generalizing z with
  | here =>
    cases c with
    | here => rfl
    | silent v => exact False.elim (v.active p)
  | silent v _ ih =>
    cases c with
    | here => exact False.elim (v.active q)
    | silent w d =>
      cases Option.some.inj ((v.move 0).symm.trans (w.move 0))
      exact ih d p q
    | read w => exact False.elim (v.active (.inl w.active))
  | read v _ ih =>
    cases c with
    | silent w => exact False.elim (w.active (.inl v.active))
    | read w d =>
      cases Option.some.inj (v.move.symm.trans w.move)
      exact ih d p q

end Machine

end StockSponsor.Live.WOEditor
