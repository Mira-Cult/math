import OperationalCommon.WORoute.StockSponsorLiveWORoute
import OperationalCommon.WOLower.StockSponsorLiveWOLower


/-!
**Search terms** · authenticated route to an unavoidable nonanalytic cut.
The same selector also finds cuts at the maximum sort. Binder and
target paths come from actual seek, with both premises checked.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)


open StockInferVisitBound (nodes)
variable {k : Nat} {P : Fm → Bool} {c d : Ctx} {p q : Pf} {s : Z3Source.Site} {z : Z3Source.Seq}

theorem length (e : lookupScope ⟨c,p⟩ s = some (d,q)) : d.length = c.length := by
  induction s generalizing c p with
  | nil =>
    have w : (c,p) = (d,q) := Option.some.inj e
    exact congrArg (fun x => List.length x.1) w.symm
  | cons n s ih =>
    change List.foldlM scopedChild (c,p) (n::s) = _ at e
    rw [List.foldlM_cons] at e
    cases w : scopedChild (c,p) n with
    | none => rw [w] at e; contradiction
    | some u =>
      rw [w] at e
      obtain ⟨c',p'⟩ := u
      rw [ih (c := c') (p := p') e]
      unfold scopedChild at w
      obtain ⟨⟨v,_⟩,_,l⟩ := Option.map_eq_some_iff.mp w
      cases l
      cases v with
      | none => rfl
      | some => exact Ctx.push_length _ _

/-- The syntax alone selects the path. The quantified data below
record properties of the checked original occurrence and premises. -/
structure Selected (P : Fm → Bool) (c : Ctx) (p : Pf) (s : Z3Source.Site) : Prop where
  chosen : locate P p = some s
  actual : ∃ b : Address, ∃ a l r u v w,
    seek ⟨c,p⟩ s = some b ∧ b.sourcePath = s ∧ b.ctx.length = c.length ∧
    b.proof = .cut a l r ∧ P a = false ∧ low c.length a = true ∧
    infer b.ctx b.proof = some u ∧ infer b.ctx l = some v ∧ infer b.ctx r = some w ∧
    nodes b.proof + s.length ≤ nodes p

theorem make (h : infer c p = some z) (e : locate P p = some s) : Selected P c p s := by
  obtain ⟨d,a,l,r,w,notP⟩ := atPath _ _ _ _ e
  obtain ⟨b,u,m,f,d₁,d₂,g,v⟩ := reached h w
  obtain ⟨x,xx⟩ := accepted (d := d) (q := l) (j := 0) g rfl
  obtain ⟨y,yy⟩ := accepted (d := d) (q := r) (j := 1) g rfl
  refine ⟨e,b,a,l,r,u,x,y,m,f,?_,d₂,notP,?_,?_,?_,?_,?_⟩
  · rw [d₁]; exact length w
  · rw [← length w]
    rw [infer] at g
    split at g
    · exact height (by assumption)
    · contradiction
  · rw [d₁,d₂,g]
  · rw [d₁,xx]
  · rw [d₁,yy]
  · rw [d₂]
    exact v

theorem location (h : infer c p = some z)
    (e : locate P p = none → False) : ∃ s, Selected P c p s := by
  cases u : locate P p with
  | none => exact False.elim (e u)
  | some s => exact ⟨s,make h u⟩

theorem premise {D : Ctx} {a : PR 2} (h : infer D p = some (Cursor.goal a .start)) :
    ∃ s, Selected small D p s := by
  obtain ⟨s,e,_⟩ := openNeeded h
  exact ⟨s,make h e⟩

#print axioms premise
#print axioms lower

end Pivot

end StockSponsor.Live.WOEditor
