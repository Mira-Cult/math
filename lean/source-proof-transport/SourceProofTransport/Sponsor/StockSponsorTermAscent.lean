import SourceProofTransport.Sponsor.StockSponsorTermAgenda
/-!
**Search terms** · exact historical batch substitution | same sealed provider |
retained EqSubst root | all ordered exteriors | higher comprehension
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)
open StockSealedRelationTermSelf (Desc NatTerm Mode Request Sketch NumSupport NatView)
open StockScopedLinkedNumber (Basis Layout prepareNumber)
open Numerals (Term)

open StockTermRelationBuckets
open StockSealedRelationTermSelf (prepare)
open Relate (response render)

open StockSetRefutePass (CodeRoof)

namespace History

variable {k n : Nat} {D E' : List Done}

theorem keep {c : Cell} {p : Tree} (e : p = response c.owner.request)
    (old : Exact D)
    (h : (if p.audit k c.owner.request.roof then some (Done.mk c.owner p::D) else none) = some E') :
    Exact E' := by
  split at h
  case isFalse => contradiction
  cases h
  intro d m
  rcases List.mem_cons.mp m with rfl | m
  · exact e
  · exact old _ m

theorem one {c : Cell} (auth : Authentic k c) (old : Exact D)
    (h : solveOne k n D c = some E') : Exact E' := by
  unfold solveOne at h
  dsimp only at h
  split at h
  case isTrue => contradiction
  cases z : c.code <;> simp only [z] at h
  · split at h
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.bind_some] at h
    obtain ⟨s,e,h⟩ := h
    cases s <;> try contradiction
    exact keep (c:=c) (Relate.prepared e) old h
  · split at h
    case isTrue => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.bind_some] at h
    obtain ⟨⟨p,ids⟩,e,h⟩ := h
    cases ids <;> try contradiction
    exact keep (c:=c) ((pinned old e).trans (Relate.prepared (auth _ z))) old h

theorem up {bs : List (List Cell)} {n : Nat} (auth : ∀ c ∈ bs.flatten, Authentic k c)
    (old : Exact D) (h : rising k bs n D = some E') : Exact E' := by
  induction bs generalizing n D with
  | nil => cases h; exact old
  | cons cs bs ih =>
    simp only [rising,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨F,hf,h⟩ := h
    rw [List.flatten_cons] at auth
    exact ih (fun c m => auth c (List.mem_append_right _ m))
      (foldGood old (fun c m _ _ => one (auth c (List.mem_append_left _ m))) hf) h

theorem stores {rs : List Request} {ids : List Job}
    (h : StockTermRelationBuckets.dispatch k n rs = some (D,ids)) :
    Exact D := by
  unfold StockTermRelationBuckets.dispatch at h
  split at h
  case isTrue => contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨B,_⟩,a,_,d,h⟩ := h
  split at h
  case isTrue => contradiction
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_,u,h⟩ := h
  split at h
  case isFalse => contradiction
  cases h
  have empty : Retains k B := by
    unfold Retains
    rw [alloc a]
    simp
  exact up (down empty d) (by intro d m; cases m) u

theorem root {s : Sketch} {C : Br} {p : Tree}
    (h : solveRootSketch k n C s = some p) : p = render (Relate.solve false) s := by
  simp only [solveRootSketch,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,⟨_,_⟩,a,⟨t,ids⟩,b,h⟩ := h
  cases ids
  case cons => contradiction
  change (if t.audit k C then some t else none) = _ at h
  split at h
  case isFalse => contradiction
  cases h
  exact pinned (stores a) b

def out (x : Exterior) := render (Relate.solve false) x.sketch

theorem exteriors {ids : List Job} {xs : List Exterior} {ns : List Nat} {ys : List Tree}
    (e : Exact D) (eq : xs.length = ns.length)
    (h : fillExteriors k D ids (xs.zip ns) = some ys) :
    ys = xs.map out := by
  induction xs generalizing ns ids ys with
  | nil =>
    rw [List.zip_nil_left,fillExteriors] at h
    split at h
    · cases h; rfl
    · contradiction
  | cons x xs ih =>
    cases ns
    case nil => contradiction
    case cons n ns =>
      rw [List.zip_cons_cons,fillExteriors] at h
      split at h
      case isTrue => contradiction
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
      obtain ⟨⟨p,rest⟩,a,h⟩ := h
      cases rest
      case cons => contradiction
      dsimp only at h
      split at h
      case isTrue => contradiction
      simp only [Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
      obtain ⟨_,b,rfl⟩ := h
      rw [pinned e a,ih (by simpa using eq) b]
      rfl

theorem countMap {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,_,_,b,rfl⟩ := h
    simp [ih b]

theorem batch {xs : List Exterior} {ys : List Tree}
    (h : solveBatch k xs = some ys) : ys = xs.map out := by
  simp only [solveBatch,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,a,⟨_,_⟩,b,c⟩ := h
  exact exteriors (stores b) (by rw [List.length_map]; exact countMap a) c

#print axioms root
#print axioms batch
end History
end StockSponsor.Static
