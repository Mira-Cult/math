import SourceProofTransport.Sponsor.StockSponsorLegacyRead
/-!
**Search terms** · historical read dispatch | exact preparation receipt |
typed owner lookup by ID | legacy lower call |
separate old request grammar and Number method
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

open StockSealedRelation (Desc Request Sketch Mode prepare)
open StockRelationBuckets

namespace Legacy

def Exact (D : List Done) := ∀ d ∈ D, Simple d.job.request → d.tree = response d.job.request

theorem pinned {D : List Done} (e : Exact D) {rank : Nat} {C : Br} {s : Sketch}
    {ids rest : List Job} {t : Tree} (ready : Ready s) (h : fillPinned D rank C s ids = some (t,rest)) :
    t = render s := by
  induction s generalizing C ids rest t with
  | ready =>
    rw [fillPinned] at h
    cases h
    rfl
  | hole r =>
    cases ids
    case nil => contradiction
    rename_i j rest'
    simp only [fillPinned,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨d,hd,h⟩ := h
    split at h
    case isFalse => contradiction
    rename_i yes
    cases h
    have exact' := e d (List.mem_of_find?_eq_some hd)
    rw [yes.2.2.2] at exact'
    exact exact' ready
  | andF _ _ _ _ l r =>
    simp only [fillPinned,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨_,_⟩,hp,⟨_,_⟩,hq,rfl,_⟩ := h
    rw [Ready] at ready
    rw [l ready.1 hp,r ready.2 hq]; rfl
  | notT _ _ ih | notF _ _ ih | andT _ _ _ ih | fresh _ _ _ _ ih | allT _ _ _ _ ih =>
    simp only [fillPinned,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨_,_⟩,hp,rfl,_⟩ := h
    rw [ih ready hp]; rfl


theorem appended {α : Type} {xs ys : List (List α)} {i : Nat} {a : α}
    (h : StockRelationBuckets.push i a xs = some ys) (b : α) (mem : b ∈ ys.flatten) :
    b = a ∨ b ∈ xs.flatten := by
  simp only [StockRelationBuckets.push,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨buf,look,h⟩ := h
  obtain ⟨l,x,r,rfl,n⟩ := StockLegacyBucketOps.findBlock xs i (List.getElem?_eq_some_iff.mp look).choose
  subst i
  rw [StockLegacyBucketOps.getAt] at look
  cases look
  rw [StockLegacyBucketOps.putAt] at h
  cases h
  simp only [List.flatten_append,List.flatten_cons,List.mem_append,List.mem_singleton] at mem ⊢
  grind


variable {k n : Nat} {A B : Agenda}
def Authentic (k : Nat) (c : Cell) := prepare k c.owner.request = some c.code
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
    (h : StockRelationBuckets.push n c A.sealed = some ys) :
    Retains k {A with sealed := ys} := by
  intro d m
  rcases appended h _ m with rfl | inOld
  · exact real
  · exact old _ inOld

theorem prep {j : Job} (old : Retains k A) (h : prepareOne k n A j = some B) :
    Retains k B := by
  unfold prepareOne at h
  split at h
  case isTrue => contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,e,_,_,⟨B,ids⟩,a,_,p,rfl⟩ := h
  have prior : Retains k B := by unfold Retains; rw [alloc a]; exact old
  refine pushed prior ?_ p
  exact e

theorem down (old : Retains k A) (h : descending k n A = some B) : Retains k B := by
  induction n generalizing A with
  | zero => cases h; exact old
  | succ n ih =>
    simp only [descending,prepareRank,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,⟨_,_,P,_,h⟩,e⟩ := h
    have init : Retains k {A with pending := P} := old
    exact ih (History.foldGood init (fun _ _ _ _ => prep) h) e

variable {D E' : List Done}

theorem one {c : Cell} (auth : Authentic k c) (old : Exact D)
    (h : solveOne k n D c = some E') : Exact E' := by
  unfold solveOne at h
  dsimp only at h
  split at h
  case isTrue => contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨⟨p,ids⟩,e,h⟩ := h
  cases ids
  case cons => contradiction
  dsimp only at h
  split at h
  case isFalse => contradiction
  cases h
  intro d m
  rcases List.mem_cons.mp m with rfl | m
  · intro ok
    have q := prepared ok auth
    exact (pinned old q.1 e).trans q.2
  · exact old _ m

theorem up {bs : List (List Cell)} {n : Nat} (auth : ∀ c ∈ bs.flatten, Authentic k c)
    (old : Exact D) (h : rising k bs n D = some E') : Exact E' := by
  induction bs generalizing n D with
  | nil => cases h; exact old
  | cons cs bs ih =>
    simp only [rising,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨F,hf,h⟩ := h
    rw [List.flatten_cons] at auth
    exact ih (fun c m => auth c (List.mem_append_right _ m))
      (History.foldGood old (fun c m _ _ => one (auth c (List.mem_append_left _ m))) hf) h


#print axioms up
end Legacy
end StockSponsor.Static
