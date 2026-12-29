import OperationalCommon.WOPreserve.StockSponsorLiveWOPreserve
import OperationalCommon.WOMandatory.StockSponsorLiveWOMandatory


/-!
**Search terms** · same essential checked cut and actual bearer of every
reactivation. Preserve scoped location under a fresh proof prefix
without identifying the new target path or fresh names with the old
ones. Quantify over shortest sources too.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open StockInferVisitBound (nodes)
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (lookupScope)

namespace Direct

variable {k : Nat} {s : Source k} {c : Cursor}

open Pivot (Selected Trim Essential Address)
open StockTheoryLeafEnvelope (seek)

/-- A single original occurrence, valid against *all* the finite
transports used by the editor. Recompute each checked address at its
new location. Only the scoped proof and context are invariant. -/
def Carries (s : Source k) (P : Fm → Bool) (j : Z3Source.Site) :=
  Selected P (context k) s.proof j ∧
  ∃ (C : Ctx) (a : Fm) (l r : Pf),
    P a = false ∧ Pivot.low k a = true ∧
    lookupScope ⟨context k,s.proof⟩ j = some (C,.cut a l r) ∧
    (Trim P (context k) s.proof → Essential P C a l r) ∧
    ∀ p v, Copy s p v →
      Selected P (context k) p (v ++ j) ∧
      ∃ b : Pivot.Address, seek ⟨context k,p⟩ (v ++ j) = some b ∧
        b.sourcePath = v ++ j ∧ b.ctx = C ∧ b.proof = .cut a l r

theorem inherited {P : Fm → Bool} {j : Z3Source.Site} (z : Selected P (context k) s.proof j) :
    Carries s P j := by
  obtain ⟨b,a,l,r,u,_,_,e,_,_,f,d,y,i,_⟩ := z.actual
  have w := StockIndexedSourceScopedRoute.lookupExact e
  rw [f] at w i
  rw [context,Ctx.push_length,Ctx.empty,List.length_replicate] at y
  refine ⟨z,b.ctx,a,l,r,d,y,w,fun h => (h.subproof w).essential i d,?_⟩
  intro p v h
  have q := (h.same j).trans w
  obtain ⟨_,a⟩ := h.checked
  obtain ⟨t,_,e₁,e₂,e₃,e₄,_⟩ := Pivot.reached a q
  exact ⟨h.charge z,t,e₁,e₂,e₃,e₄⟩

theorem unavoidable (s : Source k) : ∃ j, Carries s Pivot.small j := by
  obtain ⟨j,w⟩ := Pivot.premise s.checked
  exact ⟨j,inherited w⟩

theorem necessary (s : Source k) (m : Pivot.Minimal k s.code) :
    ∃ j, Carries s (Pivot.testCut k) j := by
  obtain ⟨j,w⟩ := Pivot.openMinimal m s.checked
  exact ⟨j,inherited w⟩

theorem hardInput (h : 2 ≤ k) {full} {t} (e : Tree.Earlier t (Levels.level k full))
    (w : Nat) (P : Fm → Bool) :
    ∃ s : Source k, Machine.Needs k w t s.code ∧ Trim P (context k) s.proof ∧
      (∀ r : Source k, r.code = s.code → ∃ j, Carries r (Pivot.testCut k) j) := by
  obtain ⟨i,u⟩ := Machine.needs h e w
  obtain ⟨q,a⟩ := (inhabited (p := i.code) h).mp ⟨_,i.checked⟩
  obtain ⟨r,v,f⟩ := Pivot.trim P a
  refine ⟨⟨h,i.code,r,v⟩,u,f,?_⟩
  intro z p
  apply necessary
  rw [p]
  exact Pivot.indispensable u

#print axioms inherited
#print axioms hardInput

end Direct

end StockSponsor.Live.WOEditor
