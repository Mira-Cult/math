import OperationalCommon.WOOccurrence.StockSponsorLiveWOOccurrence
import FiniteOrderAnalysis.Internal.ApertureSound


/-!
**Search terms** · first cut outside a permitted family, executable selection in
the actual Stock syntax, ordered child paths, scoped source lookup.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)


variable {C : Ctx} {P : Fm → Bool} {p : Pf} {u v : Option Site}

def fork : Option Site → Option Site → Option Site
  | some a, _ => some (0::a)
  | none, t => t.map (List.cons 1)

def locate (P : Fm → Bool) : Pf → Option Site
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p
  | .negL p | .negR p | .impR p | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p
  | .allL _ _ _ p | .exR _ _ _ p | .allR _ _ _ p | .exL _ _ _ p =>
    (locate P p).map (List.cons 0)
  | .impL l r | .andR l r | .orL l r => fork (locate P l) (locate P r)
  | .cut a l r => if P a then fork (locate P l) (locate P r) else some []
  | _ => none

theorem clear : fork u v = none ↔ u = none ∧ v = none := by cases u <;> cases v <;> simp [fork]

theorem cut {a l r} : locate P (.cut a l r) = none ↔
    P a ∧ locate P l = none ∧ locate P r = none := by
  cases q : P a <;> simp [locate,q,clear]

def Found (P : Fm → Bool) (C : Ctx) (p : Pf) (s : Site) :=
  ∃ D a x y, lookupScope ⟨C,p⟩ s = some (D,.cut a x y) ∧ P a = false

theorem prepend {D : Ctx} {q : Pf} {j : Nat} {s : Site}
    (m : scopedChild (C,p) j = some (D,q)) (h : Found P D q s) : Found P C p (j::s) := by
  obtain ⟨z,a,l,r,e,w⟩ := h
  refine ⟨z,a,l,r,?_,w⟩
  change List.foldlM scopedChild (C,p) (j::s) = _
  rw [List.foldlM,m]
  exact e

theorem fromFork {l r : Pf}
    (left : scopedChild (C,p) 0 = some (C,l)) (right : scopedChild (C,p) 1 = some (C,r))
    (a : ∀ s, locate P l = some s → Found P C l s)
    (b : ∀ s, locate P r = some s → Found P C r s)
    {s : Site} (e : fork (locate P l) (locate P r) = some s) : Found P C p s := by
  cases x : locate P l with
  | some v =>
    rw [x,fork] at e
    cases e
    exact prepend left (a _ x)
  | none =>
    rw [x,fork] at e
    obtain ⟨z,q,rfl⟩ := Option.map_eq_some_iff.mp e
    exact prepend right (b z q)

theorem atPath (P : Fm → Bool) (C : Ctx) (p : Pf) (s : Site)
    (e : locate P p = some s) : Found P C p s := by
  induction p generalizing C s with
  | cut a l r i j =>
    rw [locate] at e
    split at e
    · exact fromFork rfl rfl (i C) (j C) e
    · rename_i h
      cases e
      exact ⟨C,a,l,r,rfl,Bool.eq_false_iff.mpr h⟩
  | impL _ _ i j | andR _ _ i j | orL _ _ i j =>
    exact fromFork rfl rfl (i C) (j C) e
  | id | botL | comp | ext | ind | pa | eqRefl | eqSubst => contradiction
  | _ =>
    rename_i ih
    rw [locate] at e
    obtain ⟨z,q,rfl⟩ := Option.map_eq_some_iff.mp e
    exact prepend rfl (ih _ z q)

end Pivot

end StockSponsor.Live.WOEditor
