import SourceProofTransport.Sponsor.StockSponsorRelationPR
import SourceProofTransport.Source.StockOrderedBucketQuote
/-!
**Search terms** · literal historical solver | ordered fill |
sameRequest reflects equality | repeated headers | pinned hole substitution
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

theorem sameLine {u v : Line} (h : lineSame u v = true) : u = v := by
  induction u generalizing v <;> cases v <;>
    simp only [lineSame,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true] at h
  all_goals grind

theorem sameList {α : Type} {eq : α → α → Bool}
    (test : ∀ x y, eq x y = true → x = y) {l r : List α} (h : listSame eq l r = true) :
    l = r := by
  induction l generalizing r <;> cases r <;> simp only [listSame,Bool.and_eq_true] at h
  · rfl
  · contradiction
  · contradiction
  · congr 1
    · exact test _ _ h.1
    · apply_assumption
      exact h.2

theorem sameBasis (d e : Basis) (h : basisSame d e = true) : d = e := by
  simp only [basisSame,Bool.and_eq_true,decide_eq_true_eq] at h
  cases d; cases e
  obtain ⟨⟨rfl,rfl⟩,h⟩ := h
  cases sameLine h
  rfl

theorem sameTerm {d e : NatTerm} (h : termSame d e = true) : d = e := by
  simp only [termSame,Bool.and_eq_true,decide_eq_true_eq] at h
  cases d; cases e
  obtain ⟨⟨rfl,rfl⟩,h⟩ := h
  cases sameList sameBasis h
  rfl

theorem sameDesc {u v : Desc} (h : descSame u v = true) : u = v := by
  induction u generalizing v <;> cases v <;>
    simp only [descSame,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true] at h
  all_goals grind [sameTerm]

theorem same {a b : Request} (h : sameRequest a b = true) : a = b := by
  simp only [sameRequest,Bool.and_eq_true,decide_eq_true_eq] at h
  cases a; cases b
  obtain ⟨⟨rfl,rfl,rfl,rfl⟩,h⟩ := h
  cases sameDesc h
  rfl

def Exact (D : List Done) := ∀ d ∈ D, d.tree = response d.job.request

theorem pinned {D : List Done} (e : Exact D) {rank : Nat} {C : Br} {s : Sketch}
    {ids rest : List Job} {t : Tree} (h : fillPinned D rank C s ids = some (t,rest)) :
    t = render (Relate.solve false) s := by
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
    have key := same (Bool.and_eq_true_iff.mp yes).2
    rw [e d (StockOrderedBucketQuote.lookupOwn hd),key]
    rfl
  | andF _ _ _ _ l r =>
    simp only [fillPinned,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨_,_⟩,hp,⟨_,_⟩,hq,rfl,_⟩ := h
    rw [l hp,r hq]; rfl
  | notT _ _ ih | notF _ _ ih | andT _ _ _ ih | fresh _ _ _ _ ih | allT _ _ _ _ ih =>
    simp only [fillPinned,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨⟨_,_⟩,hp,rfl,_⟩ := h
    rw [ih hp]; rfl

#print axioms pinned
end History
end StockSponsor.Static
