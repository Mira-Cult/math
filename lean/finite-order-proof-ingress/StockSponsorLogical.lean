import StockSponsorPremises
/-!
**Search terms** · priced original unary logical heads | exact inverse premise ports |
old and new source occurrences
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

theorem position {T : Frame} {W : Wanted} {u : Handle R k T} (d : Route R k T u W)
    (hk : 1 < k) (t : Seq) (check : infer d.view.h.source.cursor.ctx
      d.view.h.source.cursor.proof = some t) :
    (locate hk d.view.h).header = t :=
  Option.some.inj (d.view.h.source.checked.symm.trans check)

theorem physicalL (c : Ctx) (q : Seq) :
    physical c q 0 (.old .left 0) = left0 c := by simp [physical,left0]

theorem physicalR (c : Ctx) (q : Seq) :
    physical c q 0 (.old .right 0) = right0 c q := by simp [physical,right0]

local macro "installOne " a:ident b:ident eq:ident out:ident pay:ident own:ident t:ident sub:ident : tactic =>
  `(tactic| (
    cases ($eq)
    cases ($out)
    obtain ⟨d,enter⟩ := $pay
    have land := arrived d
    simp only [wantPlain,moveWith,$own:ident,Option.some.injEq] at land
    have q := position d $a $t (by rw [← land]; exact $sub)
    refine ⟨locate $a d.view.h,?_,?_⟩
    · simp only [address,locate,same,frameAt,← land]
    · unfold answer
      rw [q]
      change write $a (.authored $b) = _
      rw [enter,actual d.inherited]
      simp only [wantPlain,nest,enclose,physicalL,physicalR,Option.getD,indices,old_eq,keepL,keepR,
        List.map_cons,olderL,olderR,List.length_tail]
      rfl))

def negL (s : Setting) (t : Return) : Plan :=
  let c := s.1
  let q := s.2.2
  let p := t.1
  let ids := guardsAt c 1 ++ onLeft c 1 1 p.ant.length ++
    (0 :: onRight c q 1 0 (p.suc.length-1))
  extend (left0 c) denyOut (thin ids t.2)

theorem negL_eq (hk : 1 < k) {p : Pf} (own : h.source.cursor.proof = .negL p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (negL (frameAt (locate hk h))) := by
  obtain ⟨W,rec,_⟩ := prepareNegL h own
  have pay := one_route hk (h:=h) (by rw [own]; rfl) rec
  have ok := h.source.checked
  rw [own] at ok
  simp only [recipeChoices,own,logical,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at rec
  obtain ⟨_,⟨t,sub,a,_,eq⟩,out⟩ := rec
  cases a <;> try contradiction
  installOne hk h eq out pay own t sub

def negR (s : Setting) (t : Return) : Plan :=
  let c := s.1
  let q := s.2.2
  let p := t.1
  let ids := guardsAt c 1 ++ (0 :: onLeft c 1 0 (p.ant.length-1)) ++
    onRight c q 1 1 p.suc.length
  extend (right0 c q) affirmOut (thin ids t.2)

theorem negR_eq (hk : 1 < k) {p : Pf} (own : h.source.cursor.proof = .negR p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (negR (frameAt (locate hk h))) := by
  obtain ⟨W,rec,_⟩ := prepareNegR h own
  have pay := one_route hk (h:=h) (by rw [own]; rfl) rec
  have ok := h.source.checked
  rw [own] at ok
  simp only [recipeChoices,own,logical,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at rec
  obtain ⟨_,⟨t,sub,a,_,eq⟩,out⟩ := rec
  cases a <;> try contradiction
  installOne hk h eq out pay own t sub

def andL1 (s : Setting) (t : Return) : Plan :=
  let c := s.1
  let q := s.2.2
  let p := t.1
  let ids := guardsAt c 2 ++ (0 :: onLeft c 2 1 (p.ant.length-1)) ++
    onRight c q 2 0 p.suc.length
  splitAt (left0 c) (thin ids t.2)

theorem andL1_eq (hk : 1 < k) {b : Fm} {p : Pf} (own : h.source.cursor.proof = .andL1 b p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (andL1 (frameAt (locate hk h))) := by
  obtain ⟨W,rec,_⟩ := prepareAndL1 h own
  have pay := one_route hk (h:=h) (by rw [own]; rfl) rec
  have ok := h.source.checked
  rw [own] at ok
  simp only [recipeChoices,own,logical,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at rec
  obtain ⟨_,⟨t,sub,a,_,eq⟩,out⟩ := rec
  cases a <;> try contradiction
  installOne hk h eq out pay own t sub

def andL2 (s : Setting) (t : Return) : Plan :=
  let c := s.1
  let q := s.2.2
  let p := t.1
  let ids := guardsAt c 2 ++ (1 :: onLeft c 2 1 (p.ant.length-1)) ++
    onRight c q 2 0 p.suc.length
  splitAt (left0 c) (thin ids t.2)

theorem andL2_eq (hk : 1 < k) {b : Fm} {p : Pf} (own : h.source.cursor.proof = .andL2 b p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (andL2 (frameAt (locate hk h))) := by
  obtain ⟨W,rec,_⟩ := prepareAndL2 h own
  have pay := one_route hk (h:=h) (by rw [own]; rfl) rec
  have ok := h.source.checked
  rw [own] at ok
  simp only [recipeChoices,own,logical,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at rec
  obtain ⟨_,⟨t,sub,a,_,eq⟩,out⟩ := rec
  cases a <;> try contradiction
  installOne hk h eq out pay own t sub

def impR (s : Setting) (t : Return) : Plan :=
  let c := s.1
  let q := s.2.2
  let p := t.1
  let ids := guardsAt c 4 ++ (1 :: onLeft c 4 0 (p.ant.length-1)) ++
    (0 :: onRight c q 4 1 (p.suc.length-1))
  extend (right0 c q) affirmOut (splitAt 0 (extend 1 denyOut (thin ids t.2)))

theorem impR_eq (hk : 1 < k) {p : Pf} (own : h.source.cursor.proof = .impR p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (impR (frameAt (locate hk h))) := by
  obtain ⟨W,rec,_⟩ := prepareImpR h own
  have pay := one_route hk (h:=h) (by rw [own]; rfl) rec
  have ok := h.source.checked
  rw [own] at ok
  simp only [recipeChoices,own,logical,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at rec
  obtain ⟨_,⟨t,sub,a,_,eq⟩,out⟩ := rec
  cases a <;> try contradiction
  installOne hk h eq out pay own t sub

def orR1 (s : Setting) (t : Return) : Plan :=
  let c := s.1
  let q := s.2.2
  let p := t.1
  let ids := guardsAt c 4 ++ onLeft c 4 0 p.ant.length ++
    (0 :: onRight c q 4 1 (p.suc.length-1))
  extend (right0 c q) affirmOut (splitAt 0 (extend 0 denyOut (thin ids t.2)))

theorem orR1_eq (hk : 1 < k) {b : Fm} {p : Pf} (own : h.source.cursor.proof = .orR1 b p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (orR1 (frameAt (locate hk h))) := by
  obtain ⟨W,rec,_⟩ := prepareOrR1 h own
  have pay := one_route hk (h:=h) (by rw [own]; rfl) rec
  have ok := h.source.checked
  rw [own] at ok
  simp only [recipeChoices,own,orInjectRecipe,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at rec
  obtain ⟨_,⟨a,_,eq⟩,out⟩ := rec
  cases a <;> try contradiction
  simp only [Option.bind_eq_some_iff] at eq
  obtain ⟨t,sub,eq⟩ := eq
  installOne hk h eq out pay own t sub

def orR2 (s : Setting) (t : Return) : Plan :=
  let c := s.1
  let q := s.2.2
  let p := t.1
  let ids := guardsAt c 4 ++ onLeft c 4 0 p.ant.length ++
    (0 :: onRight c q 4 1 (p.suc.length-1))
  extend (right0 c q) affirmOut (splitAt 0 (extend 1 denyOut (thin ids t.2)))

theorem orR2_eq (hk : 1 < k) {b : Fm} {p : Pf} (own : h.source.cursor.proof = .orR2 b p) :
    Single (locate hk h) (same (frameAt (locate hk h)) p) (orR2 (frameAt (locate hk h))) := by
  obtain ⟨W,rec,_⟩ := prepareOrR2 h own
  have pay := one_route hk (h:=h) (by rw [own]; rfl) rec
  have ok := h.source.checked
  rw [own] at ok
  simp only [recipeChoices,own,orInjectRecipe,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at rec
  obtain ⟨_,⟨a,_,eq⟩,out⟩ := rec
  cases a <;> try contradiction
  simp only [Option.bind_eq_some_iff] at eq
  obtain ⟨t,sub,eq⟩ := eq
  installOne hk h eq out pay own t sub

#print axioms orR2_eq
end Rules
end StockSponsor.Static
