import SourceProofTransport.Sponsor.StockSponsorMatrixStart
/-!
**Search terms** · sealed general equality substitution | source formula word |
literal retained matrix | arbitrary sort | no outside authorization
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

open StockNatMatrixCov (Cell selfBasis selfCell Basis)
open Relate (D)

open Matrix

open StockTheoryLeafEnvelope (Request Cursor guardPorts reserveAt)
open StockHigherSetInitialNat (keys)
open StockIndInitialNumbers renaming recipe → cellRecipe
open StockIndOriginalGuardTable (old)
open StockNatMatrixCov (GuardCell)

namespace Provider

def unpack (x y : E) (C : Br) : Br :=
  pos (.number y)::pos (.eq x y)::pos (.number x)::pos (.conj (.number y) (.eq x y))::C

def wrap (x y : E) (p : Tree) : Tree :=
  .andT (.number x) (.conj (.number y) (.eq x y)) (.andT (.number y) (.eq x y) p)

def subst (l : Scope) (c : Ctx) (s : SortTy) (a b : Tm) (f : Fm) (C : Br) :=
  let x := Scope.term l a
  let y := Scope.term l b
  if s = .nat then
    let D := unpack x y C
    wrap x y (Matrix.build f (Matrix.change l c C x y D,D))
  else
    Matrix.build f (beginSet l c (below s) x y,C)

variable (s : Sealed R path)

theorem natSubst (a b : NumTm) (f : Fm)
    (rule : s.request.rule = .eqSubst .nat (.num a) (.num b) f) :
    Presents s (subst (Scope.trace s.request.scope) s.request.context
      .nat (.num a) (.num b) f s.request.target) := by
  intro y h
  simp only [produce,rule,StockNatEqSubstGeneric.make] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  case isTrue => contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,start,_,prep,_,run,yes⟩ := h
  split at yes
  case isFalse => contradiction
  cases yes
  rw [(Matrix.first (roster s) start).solve_eq prep run]
  simp only [subst,Scope.term,Scope.trace_eq,ite_true]
  rfl

theorem setSubst (t : SortTy) (a b : Tm) (f : Fm)
    (rule : s.request.rule = .eqSubst (.set t) a b f) :
    Presents s (subst (Scope.trace s.request.scope) s.request.context
      (.set t) a b f s.request.target) := by
  intro y h
  simp only [produce,rule,StockBucketTheoryKits.makeEq] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  case isTrue => contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,start,_,prep,_,run,yes⟩ := h
  simp only [StockBucketTheoryKits.sealResult] at yes
  split at yes
  case isFalse => contradiction
  cases yes
  rw [(fromSet (roster s) start).solve_eq prep run]
  simp only [subst,Scope.term,Scope.trace_eq]
  rfl

theorem subst_eq (t : SortTy) (a b : Tm) (f : Fm)
    (rule : s.request.rule = .eqSubst t a b f) :
    Presents s (subst (Scope.trace s.request.scope) s.request.context t a b f s.request.target) := by
  cases t with
  | nat =>
    have q := StockEqSubstSourcePorts.source s .nat a b f rule
    obtain ⟨_,rfl,_⟩ := StockNatCovOfFrame.natTerm q.left
    obtain ⟨_,rfl,_⟩ := StockNatCovOfFrame.natTerm q.right
    exact natSubst s _ _ f rule
  | set t => exact setSubst s t a b f rule

end Provider

def Rep.Provider_unpack {a : X → E} {b : X → E} {c : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Provider.unpack (a x) (b x) (c x)) := by
  simp only [Provider.unpack]
  assemble_words

def Rep.Provider_wrap {a : X → E} {b : X → E} {c : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Provider.wrap (a x) (b x) (c x)) := by
  simp only [Provider.wrap]
  assemble_words

def Rep.Provider_subst {a : X → Scope} {b : X → Ctx} {c : X → SortTy} {d : X → Tm} {e : X → Tm} {f : X → Fm} {g : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) (hf : Rep u f) (hg : Rep u g) :
    Rep u (fun x => Provider.subst (a x) (b x) (c x) (d x) (e x) (f x) (g x)) := by
  simp only [Provider.subst]
  apply Rep.ifSort
  all_goals assemble_words

#print axioms Provider.subst_eq
#print axioms Rep.Provider_subst
end StockSponsor.Static
