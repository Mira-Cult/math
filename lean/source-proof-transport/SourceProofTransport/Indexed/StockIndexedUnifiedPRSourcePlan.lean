import SourceProofTransport.Indexed.StockIndexedUnifiedPRSourceDepth

set_option warningAsError true
set_option autoImplicit false

namespace StockIndexedUnifiedPRSourcePlan
open Z3Source RichGentzen StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)
open StockCanonicalArc (Hop)
open StockLazyLogicalPlan (Walk PaidHop Route)
open StockLazyUnifiedFront (Code originalHead unary merge joinFork generatedHead fromPlan sleeve)
open StockIndexedUnifiedPRSourceArena (Locator)
open StockIndexedUnifiedPRSourceLoad (codeRefs instrRefs)
open StockIndexedUnifiedPRSourceDepth (Parent)

theorem unaryRefs {R : Root} {k : Nat} {F D : Frame} {site : Site} {n : Nat} {hs : List Hop}
    (w : Walk k site n F hs D) (q : Code R k D) (out : Code R k F)
    (compiled : unary w q = some out) : codeRefs out = codeRefs q := by
  induction w with
  | done =>
    rw [unary] at compiled
    have e := Option.some.inj compiled
    cases e
    rfl
  | more p rest ih =>
    cases read : sleeve p with
    | none => simp [unary,read,Option.bind] at compiled
    | some s =>
      cases next : unary rest q with
      | none => simp [unary,read,next,Option.bind] at compiled
      | some t =>
        have e : .sleeve s t = out := by simpa [unary,read,next,Option.bind] using compiled
        cases e
        exact ih q t next

theorem joinForkRefs {R : Root} {k : Nat} {F : Frame} {site : Site} {n : Nat} {h j : Hop}
    (l : PaidHop k site n F h) (r : PaidHop k site n F j)
    (L : Code R k (StockLazyLogicalPlan.makeRows site F n (StockLazyLogicalPlan.Op.added h.op) ++ F))
    (K : Code R k (StockLazyLogicalPlan.makeRows site F n (StockLazyLogicalPlan.Op.added j.op) ++ F))
    (out : Code R k F) (compiled : joinFork l r L K = some out) :
    codeRefs out = codeRefs L ++ codeRefs K := by
  rcases h with ⟨op,i⟩
  rcases j with ⟨jp,ix⟩
  cases op <;> cases jp <;> simp only [joinFork] at compiled <;> try contradiction
  split at compiled
  · rename_i same
    cases same
    split at compiled
    · rename_i same
      cases same
      split at compiled
      · cases compiled
        rfl
      · contradiction
    · contradiction
  · contradiction

theorem mergeRefs {R : Root} {k : Nat} {F D P : Frame} {site : Site} {n : Nat} {ls rs : List Hop}
    (l : Walk k site n F ls D) (r : Walk k site n F rs P) (L : Code R k D) (K : Code R k P)
    (out : Code R k F) (compiled : merge l r L K = some out) :
    codeRefs out = codeRefs L ++ codeRefs K := by
  induction l generalizing rs P with
  | done => cases r <;> simp [merge] at compiled
  | more left rest ih =>
    cases r with
    | done => simp [merge] at compiled
    | more right after =>
      unfold merge at compiled
      split at compiled
      · rename_i same
        cases read : sleeve left with
        | none => simp [read,Option.bind] at compiled
        | some s =>
          cases next : merge rest (same ▸ after) L K with
          | none => simp [read,next,Option.bind] at compiled
          | some t =>
            have e : .sleeve s t = out := by simpa [read,next,Option.bind] using compiled
            cases e
            exact ih _ _ _ _ next
      · cases x : unary rest L with
        | none => simp [x,Option.bind] at compiled
        | some a =>
          cases y : unary after K with
          | none => simp [x,y,Option.bind] at compiled
          | some b =>
            have exactFork : joinFork left right a b = some out := by simpa [x,y,Option.bind] using compiled
            rw [joinForkRefs left right a b out exactFork,unaryRefs rest L a x,unaryRefs after K b y]

theorem selectedRouteParent {R : Root} {k : Nat} {F : Frame} {u : Handle R k F} {W}
    (r : Route R k F u W) :
    Parent (⟨F,u⟩ : Locator R k) ⟨r.view.canonical,r.view.h⟩ := ⟨W.arc.formArc.arm,r.arrived⟩

def headRefs {R : Root} {k : Nat} {F : Frame} : StockLazyUnifiedFront.Head R k F → List (Locator R k)
  | .rule i => instrRefs i
  | _ => []

theorem sleeveRefs {R : Root} {k : Nat} {F D : Frame} (s : StockLazyUnifiedFront.Sleeve k F D)
    (p : Code R k D) : instrRefs (s.instruction p) = codeRefs p := by
  cases s <;> rfl

theorem generatedRefs {R : Root} {k : Nat} {F : Frame} (c : Code R k F)
    (h : StockLazyUnifiedFront.Head R k F) (compiled : generatedHead c = some h) :
    headRefs h = codeRefs c := by
  cases c <;> simp [generatedHead] at compiled <;> try contradiction
  all_goals subst h
  all_goals first | rfl | exact sleeveRefs _ _

open StockLazyLogicalPlan (SealedHead Children GuardAperture)
open StockLazyUnifiedFront (selectPlan)

theorem plannedRefs {R : Root} {k : Nat} {F : Frame} {u : Handle R k F}
    (p : SealedHead R k F u) (c : Code R k F) (compiled : fromPlan p = some c)
    (dest : Locator R k) (inh : dest ∈ codeRefs c) : Parent (⟨F,u⟩ : Locator R k) dest := by
  unfold fromPlan at compiled
  split at compiled
  · cases l : p.suspended.choose 0 with
    | none => simp [l,Option.bind] at compiled
    | some left =>
      rcases left with ⟨w,left⟩
      cases g : p.guard with
      | none =>
        have exactCode : unary left.trace (.view left.view) = some c := by
          simpa [l,g,Option.bind] using compiled
        rw [unaryRefs _ _ _ exactCode] at inh
        change dest ∈ [⟨left.view.canonical,left.view.h⟩] at inh
        obtain rfl := List.mem_singleton.mp inh
        exact selectedRouteParent left
      | some g' =>
        cases aperture : p.guardAperture with
        | none => simp [l,g,aperture,Option.bind] at compiled
        | some actual =>
          let owned : StockLazyUnifiedFront.Guard R k actual.D := ⟨F,u,p,actual,rfl⟩
          have exactCode : merge actual.actual left.trace (.guard owned) (.view left.view) = some c := by
            simpa [l,g,aperture,Option.bind,owned] using compiled
          rw [mergeRefs _ _ _ _ _ exactCode] at inh
          change dest ∈ [⟨left.view.canonical,left.view.h⟩] at inh
          obtain rfl := List.mem_singleton.mp inh
          exact selectedRouteParent left
  · cases l : p.suspended.choose 0 with
    | none => simp [l,Option.bind] at compiled
    | some left =>
      rcases left with ⟨w,left⟩
      cases r : p.suspended.choose 1 with
      | none => simp [l,r,Option.bind] at compiled
      | some right =>
        rcases right with ⟨v,right⟩
        have exactCode : merge left.trace right.trace (.view left.view) (.view right.view) = some c := by
          simpa [l,r,Option.bind] using compiled
        rw [mergeRefs _ _ _ _ _ exactCode] at inh
        change dest ∈ [⟨left.view.canonical,left.view.h⟩,⟨right.view.canonical,right.view.h⟩] at inh
        rcases List.mem_cons.mp inh with rfl | h
        · exact selectedRouteParent left
        · obtain rfl := List.mem_singleton.mp h
          exact selectedRouteParent right
  · contradiction

theorem selectedRefs {R : Root} {k : Nat} {F : Frame} (u : Handle R k F)
    (h : StockLazyUnifiedFront.Head R k F) (compiled : selectPlan u = some h)
    (dest : Locator R k) (inh : dest ∈ headRefs h) : Parent (⟨F,u⟩ : Locator R k) dest := by
  unfold selectPlan at compiled
  cases prepEq : StockLazyLogicalPlan.prepare u with
  | none => simp [prepEq,Option.bind] at compiled
  | some p =>
    cases body : fromPlan p with
    | none => simp [prepEq,body,Option.bind] at compiled
    | some q =>
      have entry : generatedHead q = some h := by simpa [prepEq,body,Option.bind] using compiled
      rw [generatedRefs q h entry] at inh
      exact plannedRefs p q body dest inh

#print axioms selectedRefs
#print axioms unaryRefs
#print axioms mergeRefs
#print axioms selectedRouteParent
end StockIndexedUnifiedPRSourcePlan
