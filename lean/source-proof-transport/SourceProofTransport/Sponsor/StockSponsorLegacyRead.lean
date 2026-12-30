import SourceProofTransport.Sponsor.StockSponsorTermAgenda
import SourceProofTransport.Source.StockLegacyReadPreparedStencil
/-!
**Search terms** · old relation evaluator | single Number projection |
read-only request closure | predecessor and successor sort |
shared higher shell | legacy bottom-up table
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

def Simple (r : Request) := ∃ x y i, r.d = .read x y i ∧ r.mode = .relation

def read (s : SortTy) (x y : E) (C : Br) : Tree :=
  Relate.solve true s ⟨.read x y,false,C⟩

def response (r : Request) : Tree :=
  match r.d with
  | .read x y _ => read r.sort x y r.roof
  | _ => .bot

def Ready : Sketch → Prop
  | .ready _ => True
  | .hole r => Simple r
  | .notT _ p | .notF _ p | .andT _ _ p | .allT _ _ _ p | .fresh _ _ _ p => Ready p
  | .andF _ _ p q => Ready p ∧ Ready q

def render : Sketch → Tree
  | .ready p => p
  | .hole r => response r
  | .notT a s => .notT a (render s)
  | .notF a s => .notF a (render s)
  | .andT a b s => .andT a b (render s)
  | .andF a b s t => .andF a b (render s) (render t)
  | .fresh n a j s => .fresh n a j (render s)
  | .allT n a u s => .allT n a u (render s)

open StockLegacyReadPreparedStencil (sketch child)
open StockLegacySetRefute (CodeRoof)

theorem ports (j : CodeRoof) (rev : Bool) : Simple (StockLegacyReadPreparedStencil.child j rev) :=
  ⟨j.a,j.b,10,rfl,rfl⟩

theorem higher (j : CodeRoof) : Ready (sketch j) ∧
    render (sketch j) = read (.set j.sort) j.x j.y j.C := by
  exact ⟨⟨⟨ports j false,True.intro,True.intro⟩,ports j true,True.intro,True.intro⟩,rfl⟩

open StockSealedRelation (move natRefute expose setRefute goal)

theorem prepared {k : Nat} {r : Request} {s : Sketch}
    (ok : Simple r) (h : prepare k r = some s) : Ready s ∧ render s = response r := by
  obtain ⟨x,y,i,d,m⟩ := ok
  simp only [prepare,d,Desc.ends,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  split at h
  case isTrue => contradiction
  simp only [response,d]
  cases z : r.sort <;> simp only [z] at h
  · obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [natRefute,d,expose,m] at hp
    split at hp
    case isFalse => contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hp
    obtain ⟨_,yes,rfl⟩ := hp
    repeat' first | split at yes | contradiction
    cases yes
    exact ⟨True.intro,rfl⟩
  · rename_i t
    simp only [setRefute,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,d,move.eq_1] at h
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    split at hp
    case isFalse => contradiction
    split at hq
    case isFalse => contradiction
    cases hp
    cases hq
    exact higher ⟨t,x,y,r.roof⟩

#print axioms prepared
end Legacy
end StockSponsor.Static
