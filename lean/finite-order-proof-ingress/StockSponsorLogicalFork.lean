import StockSponsorLogicalPR
/-!
**Search terms** · binary implications | or left | same shared prefix |
two independently inferred subproofs | ordered call budgets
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

def impL (s : Setting) (l r : Return) : Plan :=
  let c := s.1
  let q := s.2.2
  let L := guardsAt c 2 ++ onLeft c 2 1 l.1.ant.length ++
    (0 :: onRight c q 2 0 (l.1.suc.length-1))
  let M := guardsAt c 3 ++ (0 :: onLeft c 3 1 (r.1.ant.length-1)) ++
    onRight c q 3 0 r.1.suc.length
  extend (left0 c) denyOut (offer 0 (thin L l.2) (extend 0 affirmOut (thin M r.2)))

def orArm (s : Setting) (r : Return) : Plan :=
  let c := s.1
  let q := s.2.2
  let ids := guardsAt c 3 ++ (0 :: onLeft c 3 1 (r.1.ant.length-1)) ++
    onRight c q 3 0 r.1.suc.length
  extend 0 affirmOut (thin ids r.2)

def orL (s : Setting) (l r : Return) : Plan :=
  extend (left0 s.1) denyOut (offer 0 (orArm s l) (orArm s r))

theorem impL_eq (hk : 1 < k) {l r : Pf} (own : h.source.cursor.proof = .impL l r) :
    Double (locate hk h) (same (frameAt (locate hk h)) l) (same (frameAt (locate hk h)) r)
      (impL (frameAt (locate hk h))) := by
  obtain ⟨W,V,rec,_⟩ := prepareImpL h own
  have pay := pair_route hk (h:=h) (by rw [own]; rfl) rec
  have ok := h.source.checked
  rw [own] at ok
  simp only [recipeChoices,own,logical,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at rec
  obtain ⟨_,⟨a,ea,e⟩,_,⟨b,eb,f⟩,out⟩ := rec
  cases Option.some.inj (ea.symm.trans eb)
  cases a <;> try contradiction
  obtain ⟨t,sub,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨m,other,f⟩ := Option.bind_eq_some_iff.mp f
  cases e
  cases f
  cases out
  obtain ⟨d,g,enter⟩ := pay
  have land := arrived d
  have next := arrived g
  simp only [wantPlain,moveWith,own,Option.some.injEq] at land next
  have q := position d hk t (by rw [← land]; exact sub)
  have z := position g hk m (by rw [← next]; exact other)
  refine ⟨locate hk d.view.h,locate hk g.view.h,?_,?_,?_⟩
  · simp only [address,locate,same,frameAt,← land]
  · simp only [address,locate,same,frameAt,← next]
  · unfold answer
    rw [q,z]
    change write hk (.authored h) = _
    rw [enter,actual d.inherited,actual g.inherited]
    simp only [wantPlain,share,nest,enclose,physicalL,Option.getD,indices,old_eq,keepR,
      List.map_cons,olderL,olderR,List.length_tail]
    rfl

theorem orL_eq (hk : 1 < k) {l r : Pf} (own : h.source.cursor.proof = .orL l r) :
    Double (locate hk h) (same (frameAt (locate hk h)) l) (same (frameAt (locate hk h)) r)
      (orL (frameAt (locate hk h))) := by
  obtain ⟨W,V,rec,_⟩ := prepareOrL h own
  have pay := pair_route hk (h:=h) (by rw [own]; rfl) rec
  have ok := h.source.checked
  rw [own] at ok
  simp only [recipeChoices,own,logical,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at rec
  obtain ⟨_,⟨t,sub,a,ea,e⟩,_,⟨m,other,b,eb,f⟩,out⟩ := rec
  cases Option.some.inj (ea.symm.trans eb)
  cases a <;> try contradiction
  cases e
  cases f
  cases out
  obtain ⟨d,g,enter⟩ := pay
  have land := arrived d
  have next := arrived g
  simp only [wantPlain,moveWith,own,Option.some.injEq] at land next
  have q := position d hk t (by rw [← land]; exact sub)
  have z := position g hk m (by rw [← next]; exact other)
  refine ⟨locate hk d.view.h,locate hk g.view.h,?_,?_,?_⟩
  · simp only [address,locate,same,frameAt,← land]
  · simp only [address,locate,same,frameAt,← next]
  · unfold answer
    rw [q,z]
    change write hk (.authored h) = _
    rw [enter,actual d.inherited,actual g.inherited]
    simp only [wantPlain,share,nest,enclose,physicalL,Option.getD,indices,old_eq,keepR,
      List.map_cons,olderL,olderR,List.length_tail]
    rfl

end Rules

def Rep.Rules_impL {a : X → Setting} {b : X → Return} {c : X → Return}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Rules.impL (a x) (b x) (c x)) := by
  simp only [Rules.impL]
  assemble_words

def Rep.Rules_orArm {a : X → Setting} {b : X → Return}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Rules.orArm (a x) (b x)) := by
  simp only [Rules.orArm]
  assemble_words

def Rep.Rules_orL {a : X → Setting} {b : X → Return} {c : X → Return}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Rules.orL (a x) (b x) (c x)) := by
  simp only [Rules.orL]
  assemble_words

end StockSponsor.Static
