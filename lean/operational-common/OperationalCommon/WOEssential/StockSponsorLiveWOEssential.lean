import OperationalCommon.WOTrim.StockSponsorLiveWOTrim


/-!
**Search terms** · strong non-erasure condition at actual Stock cuts.
Every proof of this cut's own conclusion needs strictly more offending
cuts than the sum of both its input counts. Neither active head can be
weakened in, even if the side formulas print alike.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)


variable {C : Ctx} {p l r : Pf} {a : Fm} {P : Fm → Bool}
  {z : Z3Source.Seq} {w : Z3Source.Site}

structure Essential (P : Fm → Bool) (C : Ctx) (a : Fm) (l r : Pf) : Prop where
  outside : P a = false
  harder : ∀ x, infer C x = infer C (.cut a l r) →
    count P l + count P r < count P x
  left : ∀ b q, l ≠ .wkR b q
  right : ∀ b q, r ≠ .wkL b q

theorem Trim.essential (h : Trim P C (.cut a l r))
    (m : infer C (.cut a l r) = some z) (b : P a = false) : Essential P C a l r := by
  refine ⟨b,fun _ => h.pivotal b,?_,?_⟩
  · rintro y q rfl
    have e : infer C q = some z := by
      cases e : infer C q with
      | none => simp [infer,e] at m
      | some u =>
        cases u
        simp only [infer,e] at m
        grind only
    have z := h.pivotal b (e.trans m.symm)
    rw [count] at z
    omega
  · rintro y q rfl
    have e : infer C q = some z := by
      cases e : infer C q with
      | none => simp [infer,e] at m
      | some u =>
        cases u
        simp only [infer,e] at m
        grind only
    have z := h.pivotal b (e.trans m.symm)
    rw [count] at z
    omega

theorem required (h : Trim P C p) (a : Selected P C p w) :
    ∃ b : Address, ∃ f l r,
      seek ⟨C,p⟩ w = some b ∧ b.proof = .cut f l r ∧ Essential P b.ctx f l r := by
  obtain ⟨b,f,l,r,u,_,_,d,_,_,e,g,_,m,_⟩ := a.actual
  have v := StockIndexedSourceScopedRoute.lookupExact d
  rw [e] at v m
  exact ⟨b,f,l,r,d,e,(h.subproof v).essential m g⟩

#print axioms required

end Pivot

end StockSponsor.Live.WOEditor
