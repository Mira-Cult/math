import SourceProofTransport.Sponsor.StockSponsorNatPair
/-!
**Search terms** · all finite order reflexivity | mixed arithmetic and set
dispatch | source-based equality | actual original provider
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

namespace Provider

def values (l : Scope) (c : Ctx) := (List.range (c.depth .nat)).map (Scope.names l .nat)
def self (l : Scope) (c : Ctx) (t : NumTm) : NumPlan :=
  ⟨t,values l c,selfLayout (Scope.names l) c 0⟩

def lowRefl (l : Scope) (c : Ctx) (t : NumTm) (C : Br) : Tree :=
  let p := self l c t
  pair ⟨C,p,p,.refl (Scope.numeral l t)⟩

def refl (l : Scope) (c : Ctx) (t : SortTy) (a : Tm) (C : Br) : Tree :=
  if t = .nat then lowRefl l c (Port.digit a) C else highRefl l (below t) a C

theorem low_eq (s : Sealed R path) (t : NumTm) (rule : s.request.rule = .eqRefl .nat (.num t)) :
    Presents s (lowRefl (Scope.trace s.request.scope) s.request.context t s.request.target) := by
  intro y h
  simp only [produce,rule,policy,StockAllTheoryDirect.knownTheory,StockTheoryNatCovKits.knownTheory,
    StockTheoryNatCovKits.knownNatRefl] at h
  split at h
  case isTrue => contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,e,rfl⟩ := h
  rw [pair_eq e]
  simp only [lowRefl,self,values,Scope.numeral,Scope.trace_eq]

theorem refl_eq (s : Sealed R path) (t : SortTy) (a : Tm) (rule : s.request.rule = .eqRefl t a) :
    Presents s (refl (Scope.trace s.request.scope) s.request.context t a s.request.target) := by
  cases t with
  | nat =>
    obtain ⟨n,rfl,_⟩ := StockNatCovOfFrame.natTerm (StockEqReflHigherSource.original s .nat a rule).2.1
    exact low_eq s n rule
  | set t => exact high_eq s t a rule

end Provider

def Rep.Provider_values {l : X → Scope} {c : X → Ctx} (p : Rep u l) (q : Rep u c) :
    Rep u (fun x => Provider.values (l x) (c x)) :=
  Rep.tabulate _ (q.Ctx_depth Rep.sortNat).List_range p.namesNat

def Rep.Provider_self {l : X → Scope} {c : X → Ctx} {t : X → NumTm}
    (p : Rep u l) (q : Rep u c) (h : Rep u t) :
    Rep u (fun x => Provider.self (l x) (c x) (t x)) :=
  h.NumPlan_mk (p.Provider_values q)
    (Rep.StockTheoryNatCovKits_selfLayout (ν:=fun x => Scope.names (l x)) p.namesNat q (Rep.K 0))

def Rep.Provider_lowRefl {a : X → Scope} {b : X → Ctx} {c : X → NumTm} {d : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Provider.lowRefl (a x) (b x) (c x) (d x)) := by
  simp only [Provider.lowRefl]
  assemble_words

def Rep.Provider_refl {a : X → Scope} {b : X → Ctx} {c : X → SortTy} {d : X → Tm} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Provider.refl (a x) (b x) (c x) (d x) (e x)) := by
  unfold Provider.refl
  apply Rep.ifSort
  all_goals assemble_words

#print axioms Provider.refl_eq
#print axioms Rep.Provider_refl
end StockSponsor.Static
