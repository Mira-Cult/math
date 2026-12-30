import SourceProofTransport.Sponsor.StockSponsorReflProvider
/-!
**Search terms** · literal arithmetic fill | fold over chronological hole list |
path lifting | two-argument implication | exact Number placement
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

open StockIndexedCutTree (Frame Row Role Read)
open StockIndexedCutTree.Full (ILine ITree)
open StockIndexedCutTree.Full.Lift (firstRead chooseRead annotateLine annotateTree rewriteLine)
open StockLogicalBase (embed)
open StockIndexedCutTree renaming bracket → rows

open StockTheoryLeafEnvelope (Root Sealed construct Reply Kit)
open StockLazyShellLocal (Handle Leaf)
open StockPreparedReady (prepareStart Installed)
open StockRetainedTheory (constructRetained constructExact)
open StockAllTheoryReadyUnified (policy)
variable {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}

open Z3Source (Ctx)
open StockTheoryLeafEnvelope (nominal Binder)
open StockRetainedTheory (produce)
open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)
variable {path : List Nat}

open StockNatMatrixCov (NumPlan NatPair)
open StockTheoryNatCovKits (selfLayout)
open StockScopedLinkedNumber (Layout)
open StockNatPairHistorical (leftRoof rightRoof)

namespace Patch

open StockNatMatrixCov (Hole attach ready reserve withImpF withImpT
  plugAt solve notT notF andT andF allT fresh)
abbrev Draft := StockNatMatrixCov.Plan


def place (p : Tree) : List Nat → Tree → Tree
  | [],_ => p
  | 0::s,.notT a t => .notT a (place p s t)
  | 0::s,.notF a t => .notF a (place p s t)
  | 0::s,.andT a b t => .andT a b (place p s t)
  | 0::s,.andF a b l r => .andF a b (place p s l) r
  | 1::s,.andF a b l r => .andF a b l (place p s r)
  | 0::s,.allT k a b t => .allT k a b (place p s t)
  | 0::s,.fresh k a n t => .fresh k a n (place p s t)
  | _,_ => .bot

theorem plug {h : Hole} {z : Tree} {C : Br} {p : Tree} {path : List Nat} {t : Tree}
    (e : plugAt k h z C p path = some t) : t = place z path p := by
  induction path generalizing p C t with
  | nil =>
    cases p <;> try contradiction
    rw [plugAt] at e
    split at e
    · cases e; rfl
    · contradiction
  | cons i is ih =>
    cases i with
    | zero => cases p <;> first | contradiction | (rw [plugAt] at e; obtain ⟨_,hp,rfl⟩ := Option.map_eq_some_iff.mp e; rw [ih hp]; rfl)
    | succ i =>
      cases i <;> cases p <;> try contradiction
      rw [plugAt] at e
      obtain ⟨_,hp,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [ih hp]; rfl

def applyOne (p : Tree) (h : Hole) := place (Provider.pair h.need) h.path p
def render (p : Draft) := p.holes.foldl applyOne p.draft

theorem install {hs : List Hole} {ts : List Tree} {C : Br} {p q : Tree}
    (e : hs.mapM (fun h => h.need.solve k) = some ts)
    (i : (hs.zip ts).foldlM
      (fun tree (h,z) => plugAt k h z C tree h.path) p = some q) :
    q = hs.foldl applyOne p := by
  induction hs generalizing p ts with
  | nil => cases e; cases i; rfl
  | cons h hs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at e
    obtain ⟨t,ht,_,tail,rfl⟩ := e
    simp only [List.zip_cons_cons,List.foldlM_cons,Option.bind_eq_bind,
      Option.bind_eq_some_iff] at i
    obtain ⟨_,step,rest⟩ := i
    rw [ih tail rest,plug step,Provider.pair_eq ht]; rfl

theorem exact {C : Br} {p : Draft} {t : Tree} (h : solve k C p = some t) :
    t = render p := by
  simp only [solve,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,e,_,i,h⟩ := h
  split at h
  case isFalse => contradiction
  cases h
  exact install e i

variable {s : List Nat} {w : Tree → Tree}

theorem lift (go : ∀ (z : Tree) (path : List Nat) (p : Tree),
    place z (s ++ path) (w p) = w (place z path p))
    (hs : List Hole) (p : Tree) :
    (hs.map (fun h => {h with path := s ++ h.path})).foldl applyOne (w p) =
      w (hs.foldl applyOne p) := by
  induction hs generalizing p with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.map_cons,List.foldl_cons,applyOne,go]
    exact ih _

theorem left_right (a b : E) (p q : Draft) :
    render (andF a b p q) = .andF a b (render p) (render q) := by
  unfold render andF StockNatMatrixCov.two attach
  rw [List.foldl_append,lift (w:=fun t => Tree.andF a b t q.draft) (by intros; rfl),
    lift (w:=Tree.andF a b _) (by intros; rfl)]

theorem imply_T (a b : E) (p q : Draft) :
    render (withImpT a b p q) = impT a b (render p) (render q) := by
  unfold render withImpT StockNatMatrixCov.two attach
  rw [List.foldl_append,lift (w:=fun t => impT a b t q.draft) (by intros; rfl),
    lift (w:=impT a b _) (by intros; rfl)]

theorem literal (p : Tree) : render (ready p) = p := rfl
theorem request (p : NatPair) : render (reserve p) = Provider.pair p := rfl

theorem notT_eq (a : E) (p : Draft) :
    render (notT a p) = Tree.notT a (render p) :=
  lift (s:=[0]) (w:=Tree.notT a) (by intros; rfl) p.holes p.draft

theorem notF_eq (a : E) (p : Draft) :
    render (notF a p) = Tree.notF a (render p) :=
  lift (s:=[0]) (w:=Tree.notF a) (by intros; rfl) p.holes p.draft

theorem andT_eq (a : E) (b : E) (p : Draft) :
    render (andT a b p) = Tree.andT a b (render p) :=
  lift (s:=[0]) (w:=Tree.andT a b) (by intros; rfl) p.holes p.draft

theorem allT_eq (n : Nat) (a : E) (b : E) (p : Draft) :
    render (allT n a b p) = Tree.allT n a b (render p) :=
  lift (s:=[0]) (w:=Tree.allT n a b) (by intros; rfl) p.holes p.draft

theorem fresh_eq (k : Nat) (a : E) (n : Nat) (p : Draft) :
    render (fresh k a n p) = Tree.fresh k a n (render p) :=
  lift (s:=[0]) (w:=Tree.fresh k a n) (by intros; rfl) p.holes p.draft

theorem withImpF_eq (a : E) (b : E) (p : Draft) :
    render (withImpF a b p) = impF a b (render p) :=
  lift (s:=[0,0,0]) (w:=impF a b) (by intros; rfl) p.holes p.draft

#print axioms exact
#print axioms imply_T
end Patch
end StockSponsor.Static
