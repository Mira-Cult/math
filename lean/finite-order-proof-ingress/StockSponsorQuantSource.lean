import StockSponsorLogicalFork
/-!
**Search terms** · original witness overhead | exact sibling and guard |
authored universal elimination and existential introduction | issued proof credit
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof nodeArgSmaller)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open Z3Source (SortTy NumTm Tm Fm Pf Seq Ctx Site infer)
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Frame Role Read Row ThinMap)
open StockIndexedCutTree renaming bracket → rows
open StockTheoryLeafEnvelope (Root Cursor nominal move moveWith seek asRule)
open StockLazyShellLocal (Handle Origin hdr)
open StockLazyUnifiedFront (Code Head originalHead revealHead)
open StockLazyLogicalPlan (routeIndices)
open Occurrence

variable {X Y Z A B : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}
variable {R : Root} {k : Nat} {F D P : Frame} {h : Handle R k F}

open StockLogicalBase (Side physical older keepL keepR)
open StockLogicalInput23 (GuardKey GuardOrigin GuardRoute guardKeys keyIndex oldGuards openedGuards ScopeArc)
open StockCanonicalArc (Wanted incidence guardIndex formIndex)

open Paths
open Rules
open StockLazyLogicalPlan (Route recipeChoices)
open StockLazyUnifiedFront (requiresRecipe)
open StockLazyUnifiedPreparation
open StockCanonicalArc (wantPlain eigenRecipe orInjectRecipe)
open StockCanonicalArcAll (logical specializes)

namespace Rules

open StockIndexedQuantifierRoster (WitnessPick allWitnessRoster exWitnessRoster)

def allL (S : Setting) (s : SortTy) (a : Fm) (w : Tm) (t : Return) : Plan :=
  let c := S.1
  let q := S.2.2
  let ids := guardsAt c 4 ++ (0 :: onLeft c 4 1 (t.1.ant.length-1)) ++
    onRight c q 4 0 t.1.suc.length
  let guard := Plan.reserve (Port.witness false S.2.1 c q s a w)
  extend (left0 c) selectBody (extend 0 denyOut
    (offer 0 guard (extend 0 affirmOut (thin ids t.2))))

def exR (S : Setting) (s : SortTy) (a : Fm) (w : Tm) (t : Return) : Plan :=
  let c := S.1
  let q := S.2.2
  let ids := guardsAt c 4 ++ onLeft c 4 0 t.1.ant.length ++
    (0 :: onRight c q 4 1 (t.1.suc.length-1))
  let guard := Plan.reserve (Port.witness true S.2.1 c q s a w)
  extend (right0 c q) affirmOut (extend 0 selectBody (extend 0 denyOut
    (offer 0 guard (thin ids t.2))))

theorem allL_eq (hk : 1 < k) {s : SortTy} {a : Fm} {w : Tm} {p : Pf}
    (own : h.source.cursor.proof = .allL s a w p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p)
      (allL (frameAt (locate hk h)) s a w) := by
  obtain ⟨W,pick⟩ := picked_allL h own
  have recE := (allWitnessRoster h hk own W pick).picked
  have duty := Port.allL h.source.checked own recE
  have pay := witness_route hk (h:=h) (by rw [own]; rfl) recE
  have ok := h.source.checked
  rw [own] at ok
  simp only [WitnessPick,own,specializes,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at pick
  obtain ⟨t,sub,chosen⟩ := pick
  obtain ⟨d,hs,gs,enter⟩ := pay
  rw [duty] at enter
  cases chosen
  have land := arrived d
  simp only [moveWith,own,Option.some.injEq] at land
  have q := position d hk t (by rw [← land]; exact sub)
  refine ⟨locate hk d.view.h,?_,?_⟩
  · simp only [address,locate,same,frameAt,← land]
  · unfold answer
    rw [q]
    change write hk (.authored h) = _
    rw [enter,actual d.inherited]
    simp only [StockLazyLogicalPlan.guardSteps,Option.map_some,Option.some.injEq] at gs
    rw [← gs]
    simp only [share,nest,enclose,physicalL,Option.getD,indices,old_eq,keepR,
      List.map_cons,olderL,olderR,List.length_tail]
    rfl

theorem exR_eq (hk : 1 < k) {s : SortTy} {a : Fm} {w : Tm} {p : Pf}
    (own : h.source.cursor.proof = .exR s a w p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p)
      (exR (frameAt (locate hk h)) s a w) := by
  obtain ⟨W,pick⟩ := picked_exR h own
  have recE := (exWitnessRoster h hk own W pick).picked
  have duty := Port.exR h.source.checked own recE
  have pay := witness_route hk (h:=h) (by rw [own]; rfl) recE
  have ok := h.source.checked
  rw [own] at ok
  simp only [WitnessPick,own,specializes,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at pick
  obtain ⟨t,sub,chosen⟩ := pick
  obtain ⟨d,hs,gs,enter⟩ := pay
  rw [duty] at enter
  cases chosen
  have land := arrived d
  simp only [moveWith,own,Option.some.injEq] at land
  have q := position d hk t (by rw [← land]; exact sub)
  refine ⟨locate hk d.view.h,?_,?_⟩
  · simp only [address,locate,same,frameAt,← land]
  · unfold answer
    rw [q]
    change write hk (.authored h) = _
    rw [enter,actual d.inherited]
    simp only [StockLazyLogicalPlan.guardSteps,Option.map_some,Option.some.injEq] at gs
    rw [← gs]
    simp only [share,nest,enclose,physicalR,Option.getD,indices,old_eq,keepL,
      List.map_cons,olderL,olderR,List.length_tail]
    rfl

end Rules

def Rep.Rules_allL {a : X → Setting} {b : X → SortTy} {c : X → Fm} {d : X → Tm} {e : X → Return}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Rules.allL (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Rules.allL]
  assemble_words

def Rep.Rules_exR {a : X → Setting} {b : X → SortTy} {c : X → Fm} {d : X → Tm} {e : X → Return}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Rules.exR (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Rules.exR]
  assemble_words

#print axioms Rules.exR_eq
#print axioms Rules.allL_eq
end StockSponsor.Static
