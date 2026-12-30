import SourceProofTransport.Sponsor.StockSponsorTermBucket
/-!
**Search terms** · bottom up rank buckets | exact sealed phase |
conservation of preparation records | arbitrary successful dispatch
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

theorem appended {α : Type} {xs ys : List (List α)} {i : Nat} {a : α}
    (h : StockTermRelationBuckets.push i a xs = some ys) (b : α) (mem : b ∈ ys.flatten) :
    b = a ∨ b ∈ xs.flatten := by
  simp only [StockTermRelationBuckets.push,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨buf,look,h⟩ := h
  obtain ⟨l,x,r,rfl,n⟩ := StockBucketAgendaOps.findBlock xs i (List.getElem?_eq_some_iff.mp look).choose
  subst i
  rw [StockBucketAgendaOps.getAt] at look
  cases look
  rw [StockBucketAgendaOps.putAt] at h
  cases h
  simp only [List.flatten_append,List.flatten_cons,List.mem_append,List.mem_singleton] at mem ⊢
  grind

theorem foldGood {α β : Type} {f : α → β → Option α} {a b : α} {xs : List β}
    {P : α → Prop} (base : P a)
    (step : ∀ c ∈ xs, ∀ d e, P d → f d c = some e → P e)
    (h : xs.foldlM f a = some b) : P b := by
  induction xs generalizing a with
  | nil => cases h; exact base
  | cons x xs ih =>
    simp only [List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨d,hd,t⟩ := h
    exact ih (step _ (.head _) _ _ base hd) (fun c m => step c (.tail _ m)) t

variable {k n : Nat} {A B : Agenda}
def Authentic (k : Nat) (c : Cell) := ∀ s, c.code = .higher s → prepare k c.owner.request = some s
def Retains (k : Nat) (A : Agenda) := ∀ c ∈ A.sealed.flatten, Authentic k c

theorem alloc {rs : List Request} {ids : List Job}
    (h : allocAll A rs = some (B,ids)) : B.sealed = A.sealed := by
  induction rs generalizing A ids with
  | nil => cases h; rfl
  | cons r rs ih =>
    simp only [allocAll,allocate,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,⟨_,_,rfl⟩,⟨_,_⟩,e,rfl,_⟩ := h
    have eq := ih e
    exact eq

theorem pushed {c : Cell} {ys : List (List Cell)} (old : Retains k A) (real : Authentic k c)
    (h : StockTermRelationBuckets.push n c A.sealed = some ys) :
    Retains k {A with sealed := ys} := by
  intro d m
  rcases appended h _ m with rfl | inOld
  · exact real
  · exact old _ inOld

theorem prep {j : Job} (old : Retains k A) (h : prepareOne k n A j = some B) :
    Retains k B := by
  unfold prepareOne at h
  dsimp only at h
  split at h
  case isTrue => contradiction
  cases s : j.request.sort <;> rw [s] at h
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
    obtain ⟨⟨_,_⟩,_,_,_,h⟩ := h
    split at h
    case isTrue => contradiction
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨_,p,rfl⟩ := h
    refine pushed old ?_ p
    intro s h; contradiction
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,e,_,_,⟨B,ids⟩,a,_,p,rfl⟩ := h
    have prior : Retains k B := by unfold Retains; rw [alloc a]; exact old
    refine pushed prior ?_ p
    intro s h; cases h; exact e

theorem down (old : Retains k A) (h : descending k n A = some B) : Retains k B := by
  induction n generalizing A with
  | zero => cases h; exact old
  | succ n ih =>
    simp only [descending,prepareRank,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,⟨_,_,P,_,h⟩,e⟩ := h
    have init : Retains k {A with pending := P} := old
    exact ih (foldGood init (fun _ _ _ _ => prep) h) e

#print axioms down
end History
end StockSponsor.Static
