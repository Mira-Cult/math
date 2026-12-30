import SourceProofTransport.Sponsor.StockSponsorRelationOpening
/-!
**Search terms** · directed transitivity | composition of actual move |
relation hole interpretation | arbitrary lower solver |
reverse diagonal | scoped caller contract

The theorem is parametric in the interpretation of all lower holes.
It does not assume a solution to a child request. The remaining
continuation starts at the exact bracket returned by the first action.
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

open Relate

namespace Relate

open StockSealedRelationTermSelf (Continue impT' impF' useMethod openIff opening point move)

abbrev Family := SortTy → Need → Tree

def render (τ : Family) : Sketch → Tree
  | .ready p => p
  | .hole r => τ r.sort (demand r)
  | .notT a s => .notT a (render τ s)
  | .notF a s => .notF a (render τ s)
  | .andT a b s => .andT a b (render τ s)
  | .andF a b s t => .andF a b (render τ s) (render τ t)
  | .fresh n a j s => .fresh n a j (render τ s)
  | .allT n a u s => .allT n a u (render τ s)

theorem render_T (τ : Family) (a b : E) (p q : Sketch) :
    render τ (impT' a b p q) = impT a b (render τ p) (render τ q) := rfl
theorem render_F (τ : Family) (a b : E) (p : Sketch) :
    render τ (impF' a b p) = impF a b (render τ p) := rfl

def Through (τ : Family) (u : Piece) (k : Continue) (s : Sketch) :=
  ∃ p, k u.2 = some p ∧ render τ s = plugTree u (render τ p)

def viaOpen (τ : Need → Tree) (t : SortTy) (x y : E) (v : Link) :=
  openPart t x y v (τ (openAsk t x y v))

def viaPoint (τ : Need → Tree) (t : SortTy) (x y : E) (v : Link) :=
  pointPart t x y v (τ (pointAsk t x y v))

def diagonal (τ : Need → Tree) (t : SortTy) (x y : E) (v : Link) : Piece :=
  if v.rev then
    let p := viaPoint τ t x y (v.there v.roof)
    stitch p (viaOpen τ t x x (v.old p.2))
  else
    let p := viaOpen τ t x x v
    stitch p (viaPoint τ t x y (v.there p.2))

def travel (τ : Need → Tree) (t : SortTy) : D → Link → Piece
  | .read x y,v => viaOpen τ t x y v
  | .diag x y,v => diagonal τ t x y v
  | .flip d,v => travel τ t d v.swap
  | .chain d e,v =>
    if v.rev then
      let p := travel τ t e (v.there v.roof)
      stitch p (travel τ t d (v.old p.2))
    else
      let p := travel τ t d v
      stitch p (travel τ t e (v.there p.2))
  | _,v => ([],v.roof)

variable (τ : Family) {t : SortTy} {x y a b z : E} {q d : Desc} {m : Mode} {r : Bool}
  {i : Nat} {C : Br} {k : Continue} {s : Sketch}

theorem iff_ok (h : openIff z t x a y b q m r C k = some s) :
    Through τ (useIff z x a y b r C
      (τ t ⟨project q, good m, leftT z (iffBody x a y b) C⟩)) k s := by
  cases r <;>
    simp only [openIff,ite_false,ite_true,Bool.false_eq_true,useMethod,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  all_goals
    obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := h
    refine ⟨p,hp,?_⟩
    simp only [render_T,render,demand,raise]
    rfl

theorem open_ok (h : opening t x y a b q r C k = some s) :
    Through τ (viaOpen (τ t) t x y ⟨a,b,project q,r,C⟩) k s := by
  simp only [opening,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨u,hu,e⟩ := iff_ok τ hp
  rw [raise] at hu e
  refine ⟨u,hu,?_⟩
  rw [render,render,e]
  rfl

theorem point_ok (h : point t x y b q r C k = some s) :
    Through τ (viaPoint (τ t) t x y ⟨b,b,project q,r,C⟩) k s := by
  simp only [point,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨u,hu,e⟩ := iff_ok τ hp
  rw [raise] at hu e
  refine ⟨u,hu,?_⟩
  rw [render,e]
  rfl

theorem thread {u v : Piece} {p : Sketch}
    (eq : render τ s = plugTree u (render τ p)) (h : Through τ v k p) :
    Through τ (stitch u v) k s := by
  obtain ⟨y,hy,e⟩ := h
  exact ⟨y,hy,by simp only [eq,e,stitch,plugTree,List.foldr_append]⟩

theorem travel_eq (h : move t d i a b q r C k = some s) :
    Through τ (travel (τ t) t (project d) ⟨a,b,project q,r,C⟩) k s := by
  induction d generalizing i a b q r C k s with
  | read =>
    rw [move] at h
    split at h
    · exact open_ok τ h
    · contradiction
  | natSelf | natTermSelf | natLink => contradiction
  | sym d ih => rw [move] at h; exact ih h
  | diagonal x y _ _ =>
    rw [move] at h
    split at h
    case isFalse => contradiction
    cases r
    · obtain ⟨p,hp,e⟩ := open_ok τ h
      have nxt := point_ok τ hp
      rw [raise] at nxt
      exact thread τ e nxt
    · obtain ⟨p,hp,e⟩ := point_ok τ h
      have nxt := open_ok τ hp
      rw [raise] at nxt
      exact thread τ e nxt
  | trans d e left right =>
    rw [move] at h
    cases r
    · obtain ⟨p,hp,eq⟩ := left h
      have nxt := right hp
      rw [raise] at nxt
      exact thread τ eq nxt
    · obtain ⟨p,hp,eq⟩ := right h
      have nxt := left hp
      rw [raise] at nxt
      exact thread τ eq nxt

#print axioms travel_eq
end Relate
end StockSponsor.Static
