import OperationalCommon.WOSelected.StockSponsorLiveWOSelected


/-!
**Search terms** · actual one-child replug, checker congruence including
both binder cases and ordered cuts. Simultaneous additive measures for
shortest source and fewest offending cuts.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

namespace Pivot

open StockTheoryLeafEnvelope (Root seek move)
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open Aperture.Model (side add)


open StockInferVisitBound (nodes)

def count (P : Fm → Bool) : Pf → Nat
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p | .unfocusL _ p | .unfocusR _ p
  | .negL p | .negR p | .impR p | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p
  | .allL _ _ _ p | .exR _ _ _ p | .allR _ _ _ p | .exL _ _ _ p => count P p
  | .impL l r | .andR l r | .orL l r => count P l + count P r
  | .cut a l r => (if P a then 0 else 1) + count P l + count P r
  | _ => 0

def replace (x : Pf) : Pf → Nat → Pf
  | .wkL a _, 0 => .wkL a x
  | .wkR a _, 0 => .wkR a x
  | .ctrL _, 0 => .ctrL x
  | .ctrR _, 0 => .ctrR x
  | .unfocusL i _, 0 => .unfocusL i x
  | .unfocusR i _, 0 => .unfocusR i x
  | .negL _, 0 => .negL x
  | .negR _, 0 => .negR x
  | .impR _, 0 => .impR x
  | .andL1 a _, 0 => .andL1 a x
  | .andL2 a _, 0 => .andL2 a x
  | .orR1 a _, 0 => .orR1 a x
  | .orR2 a _, 0 => .orR2 a x
  | .allL s a w _, 0 => .allL s a w x
  | .allR s a u _, 0 => .allR s a u x
  | .exL s a u _, 0 => .exL s a u x
  | .exR s a w _, 0 => .exR s a w x
  | .cut a _ r, 0 => .cut a x r
  | .cut a l _, 1 => .cut a l x
  | .impL _ r, 0 => .impL x r
  | .impL l _, 1 => .impL l x
  | .andR _ r, 0 => .andR x r
  | .andR l _, 1 => .andR l x
  | .orL _ r, 0 => .orL x r
  | .orL l _, 1 => .orL l x
  | p, _ => p

variable {C D : Ctx} {p q : Pf} {j : Nat} {P : Fm → Bool}

theorem congruent (e : scopedChild (C,p) j = some (D,q)) {x : Pf}
    (h : infer D x = infer D q) :
    scopedChild (C,replace x p j) j = some (D,x) ∧
    infer C (replace x p j) = infer C p ∧
    nodes (replace x p j) + nodes q = nodes p + nodes x ∧
    count P (replace x p j) + count P q = count P p + count P x := by
  rcases j with _|_|j <;> cases p <;>
    simp only [scopedChild,child,Option.map_some,Option.map_none,Option.some.injEq,
      Option.elim,Prod.mk.injEq,reduceCtorEq] at e <;> try contradiction
  all_goals
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨rfl,?_,?_,?_⟩
    · simp only [replace,infer,h]
    · simp only [nodes,replace]; omega
    · simp only [count,replace]; omega

theorem counted : (count P p = 0) ↔ locate P p = none := by
  induction p with
  | cut a p q i j =>
    cases e : P a <;> simp [count,e,cut,i,j]
  | _ => simp_all [count,locate,clear]

end Pivot

end StockSponsor.Live.WOEditor
