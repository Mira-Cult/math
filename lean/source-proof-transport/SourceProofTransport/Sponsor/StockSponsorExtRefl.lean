import SourceProofTransport.Sponsor.StockSponsorLegacyRoot
import SourceProofTransport.Sponsor.StockSponsorRawConstructors
import SourceProofTransport.Sponsor.StockSponsorInstalled
/-!
**Search terms** · original theory leaf to selected literal material |
arbitrary typed extensionality | higher reflexivity |
closed projection to original proof syntax, lexical scope, current bracket

The historical providers check their own ports, roofs and accepted output.
For every genuine source the retained totality theorem supplies their
success. The numerical projection uses no such check as input.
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

def Presents (s : Sealed R path) (p : Tree) : Prop :=
  ∀ reply, produce s = some reply → reply = ⟨s.request,embed p⟩

theorem committed {s : Sealed R path} {p : Tree} (hk : 1 < s.request.context.length)
    (ok : Presents s p) : constructRetained s = some ⟨s.request,embed p⟩ := by
  obtain ⟨q,h,_⟩ := StockRetainedTheory.auditRetained s hk
  unfold constructRetained at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨r,e,h⟩ := h
  split at h
  case isFalse => contradiction
  cases h
  unfold constructRetained
  simp only [Option.bind_eq_bind,e,Option.bind_some]
  split
  · exact congrArg some (ok _ e)
  · contradiction

theorem selected (hk : 1 < k) (l : Leaf h) (p : Tree) (e : Presents l.seal p) :
    literal (material hk l) = fromTree p l.seal.request.target := by
  rw [material_literal hk l p (committed (l.exactHeight.symm ▸ hk) e),l.exactRoof]
  rfl

namespace Provider

def highRefl (l : Scope) (t : SortTy) (a : Tm) (C : Br) : Tree :=
  let x := Scope.term l a
  Legacy.read (.set t) x x C

theorem high_eq (s : Sealed R path) (t : SortTy) (a : Tm)
    (rule : s.request.rule = .eqRefl (.set t) a) :
    Presents s (highRefl (Scope.trace s.request.scope) t a s.request.target) := by
  intro y h
  simp only [produce,rule,policy,StockAllTheoryDirect.knownTheory,StockTheoryNatCovKits.knownTheory,
    StockTheoryRelationAdapters.theory,Legacy.original s t a rule,Option.map_some,Option.some.injEq] at h
  subst y
  simp only [highRefl,Scope.term,Scope.trace_eq]
  rfl

open StockBucketTheoryKits (extCore extPlan)
open StockSealedRelationTermSelf (diagonal)

def ext (l : Scope) (t : SortTy) (C : Br) : Tree :=
  let s := SortTy.set t
  let j := s.level
  let raw := Scope.expression ((l.bind s).bind s) (extCore t)
  let rawY := E.arr (E.guard s (.slot 0)) raw
  let rawX := E.arr (E.guard s (.slot 0)) (.all j rawY)
  let xn := bound C
  let x := E.p j xn
  let yy := E.plug x 1 rawY
  let gx := E.guard s x
  let v := E.all j yy
  let D := rightF gx v (neg (E.arr gx v) :: C)
  let yn := bound D
  let y := E.p j yn
  let gy := E.guard s y
  let dg := diagonal t x y
  let eq := E.equality s x y
  let core := E.arr dg eq
  let F := rightF gy core (neg (E.arr gy core) :: D)
  let both := rightF dg eq F
  let p := Relate.solve false s ⟨.diag x y,false,both⟩
  .fresh j rawX xn (impF gx v (.fresh j yy yn (impF gy core (impF dg eq p))))

theorem ext_render (l : Scope) (t : SortTy) (C : Br) :
    ext l t C = Relate.render (Relate.solve false) (extPlan (Scope.names l) t C) := by
  simp only [ext,Scope.expression,Scope.bind_eq]; rfl

theorem ext_eq (s : Sealed R path) (t : SortTy) (rule : s.request.rule = .ext t) :
    Presents s (ext (Scope.trace s.request.scope) t s.request.target) := by
  intro y h
  simp only [produce,rule,policy,StockExtUniformReady.provider,Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨p,hp,h⟩ := h
  split at h
  case isFalse => contradiction
  cases h
  have eq := Relate.filled (by intro r p a; exact Relate.recursive a) hp
  rw [ext_render,Scope.trace_eq,eq]

end Provider

def Rep.StockBucketTheoryKits_extCore {a : X → SortTy}
    (ha : Rep u a) :
    Rep u (fun x => StockBucketTheoryKits.extCore (a x)) := by
  simp only [StockBucketTheoryKits.extCore]
  assemble_words

def Rep.StockSealedRelationTermSelf_diagonal {a : X → SortTy} {b : X → E} {c : X → E}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockSealedRelationTermSelf.diagonal (a x) (b x) (c x)) := by
  simp only [StockSealedRelationTermSelf.diagonal]
  assemble_words

def Rep.Provider_highRefl {a : X → Scope} {b : X → SortTy} {c : X → Tm} {d : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Provider.highRefl (a x) (b x) (c x) (d x)) := by
  simp only [Provider.highRefl]
  assemble_words

def Rep.Provider_ext {a : X → Scope} {b : X → SortTy} {c : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Provider.ext (a x) (b x) (c x)) := by
  simp only [Provider.ext]
  assemble_words

#print axioms committed
#print axioms Provider.ext_eq
#print axioms Provider.high_eq
#print axioms Rep.Provider_ext
end StockSponsor.Static
