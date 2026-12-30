import StockSponsorQuantSource
/-!
**Search terms** · computed eigen names | scope extensions | exL pre-fresh roof |
arbitrary finite order introduction | source child addresses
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

open StockIndexedQuantifierRoster (EigenPick allEigenRoster exEigenRoster)

def allIn (S : Setting) (s : SortTy) (p : Pf) : Address :=
  let j := bound (Scope.roof S.2.1 S.1 S.2.2)
  (p,S.1.push s,S.2.1.hold s (.p s.level j))

def exIn (S : Setting) (s : SortTy) (a : Fm) (p : Pf) : Address :=
  let b := Scope.expression (Scope.bind S.2.1 s) a
  let e := E.all s.level (.neg (.conj (.guard s (.slot 0)) b))
  let j := bound (neg e :: Scope.roof S.2.1 S.1 S.2.2)
  (p,S.1.push s,S.2.1.hold s (.p s.level j))

def allR (S : Setting) (s : SortTy) (t : Return) : Plan :=
  let c := S.1
  let q := S.2.2
  let ids := freshAt c 5 s 1 ++ onLeft c 5 0 t.1.ant.length ++
    (0 :: onRight c q 5 1 (t.1.suc.length-1))
  family (right0 c q) (extend 0 affirmOut (splitAt 0
    (extend 1 denyOut (thin ids t.2))))

def exL (S : Setting) (s : SortTy) (t : Return) : Plan :=
  let c := S.1
  let q := S.2.2
  let ids := freshAt c 5 s 0 ++ (1 :: onLeft c 5 1 (t.1.ant.length-1)) ++
    onRight c q 5 0 t.1.suc.length
  extend (left0 c) denyOut (family 0
    (extend 0 affirmOut (splitAt 0 (thin ids t.2))))

theorem trace_snoc (bs : List StockTheoryLeafEnvelope.Binder) (i : Site) (s : SortTy) (j : Nat) :
    Scope.trace (bs ++ [⟨i,s,j⟩]) = Scope.hold (Scope.trace bs) s (.p s.level j) := by
  rw [Scope.trace,List.foldl_append]
  rfl

theorem allR_eq (hk : 1 < k) {s : SortTy} {a : Fm} {z : Seq} {p : Pf}
    (own : h.source.cursor.proof = .allR s a z p) :
    Single (locate hk h) (allIn (frameAt (locate hk h)) s p)
      (allR (frameAt (locate hk h)) s) := by
  obtain ⟨W,pick⟩ := picked_allR h own
  have recE := (allEigenRoster h own W pick).picked
  have pay := one_route hk (h:=h) (by rw [own]; rfl) recE
  have ok := h.source.checked
  rw [own] at ok
  simp only [EigenPick,own,eigenRecipe,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at pick
  obtain ⟨t,sub,chosen⟩ := pick
  cases chosen
  obtain ⟨d,enter⟩ := pay
  have land := arrived d
  simp only [moveWith,own,Option.bind_eq_bind,Option.bind_some,pure,Option.some.injEq] at land
  have q := position d hk t (by rw [← land]; exact sub)
  refine ⟨locate hk d.view.h,?_,?_⟩
  · simp only [address,locate,allIn,frameAt,← land,trace_snoc,Scope.roof,Scope.trace_eq]
    rfl
  · unfold answer
    rw [q]
    change write hk (.authored h) = _
    rw [enter,actual d.inherited]
    simp only [nest,enclose,physicalR,Option.getD,indices,open_eq,keepL,
      List.map_cons,olderL,olderR,List.length_tail]
    rfl

theorem exL_eq (hk : 1 < k) {s : SortTy} {a : Fm} {z : Seq} {p : Pf}
    (own : h.source.cursor.proof = .exL s a z p) :
    Single (locate hk h) (exIn (frameAt (locate hk h)) s a p)
      (exL (frameAt (locate hk h)) s) := by
  obtain ⟨W,pick⟩ := picked_exL h own
  have recE := (exEigenRoster h own W pick).picked
  have pay := one_route hk (h:=h) (by rw [own]; rfl) recE
  have ok := h.source.checked
  rw [own] at ok
  simp only [EigenPick,own,eigenRecipe,ok,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at pick
  obtain ⟨t,sub,chosen⟩ := pick
  cases chosen
  obtain ⟨d,enter⟩ := pay
  have land := arrived d
  simp only [moveWith,own,Option.bind_eq_bind,Option.bind_some,pure,Option.some.injEq] at land
  have q := position d hk t (by rw [← land]; exact sub)
  refine ⟨locate hk d.view.h,?_,?_⟩
  · simp only [address,locate,exIn,frameAt,← land,trace_snoc,Scope.roof,
      Scope.expression,Scope.bind_eq,Scope.trace_eq]
    rfl
  · unfold answer
    rw [q]
    change write hk (.authored h) = _
    rw [enter,actual d.inherited]
    simp only [nest,enclose,physicalL,Option.getD,indices,open_eq,keepR,
      List.map_cons,olderL,olderR,List.length_tail]
    rfl

end Rules

def Rep.Rules_allIn {a : X → Setting} {b : X → SortTy} {c : X → Pf}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Rules.allIn (a x) (b x) (c x)) := by
  simp only [Rules.allIn]
  assemble_words

def Rep.Rules_exIn {a : X → Setting} {b : X → SortTy} {c : X → Fm} {d : X → Pf}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Rules.exIn (a x) (b x) (c x) (d x)) := by
  simp only [Rules.exIn]
  assemble_words

def Rep.Rules_allR {a : X → Setting} {b : X → SortTy} {c : X → Return}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Rules.allR (a x) (b x) (c x)) := by
  simp only [Rules.allR]
  assemble_words

def Rep.Rules_exL {a : X → Setting} {b : X → SortTy} {c : X → Return}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Rules.exL (a x) (b x) (c x)) := by
  simp only [Rules.exL]
  assemble_words

#print axioms Rules.exL_eq
#print axioms Rules.allR_eq
end StockSponsor.Static
