import SourceProofTransport.Sponsor.StockSponsorExtRefl
import SourceProofTransport.Source.StockNatPairHistorical
/-!
**Search terms** · exact arithmetic atom | paired Number plans |
linked variable support | actual two guards | port erasure after checking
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

instance : Pack NumPlan := ⟨fun z => code (z.term,z.values,z.layout)⟩

def Rep.NumPlan_mk {a : X → NumTm} {b : X → List E} {c : X → Layout}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => NumPlan.mk (a x) (b x) (c x)) := ⟨(ha.pair (hb.pair hc)).out⟩

def Rep.fieldsNumPlan {f : X → NumPlan} (p : Rep u f) :
    Rep u (fun x => ((f x).term,(f x).values,(f x).layout)) := ⟨p.out⟩

def Rep.NumPlan_term {f : X → NumPlan} (p : Rep u f) :
    Rep u (fun x => (f x).term) := p.fieldsNumPlan.first
def Rep.NumPlan_values {f : X → NumPlan} (p : Rep u f) :
    Rep u (fun x => (f x).values) := p.fieldsNumPlan.second.first
def Rep.NumPlan_layout {f : X → NumPlan} (p : Rep u f) :
    Rep u (fun x => (f x).layout) := p.fieldsNumPlan.second.second

instance : Pack NatPair := ⟨fun z => code (z.roof,z.l,z.r,z.line)⟩

def Rep.NatPair_mk {a : X → Br} {b : X → NumPlan} {c : X → NumPlan} {d : X → Line}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => NatPair.mk (a x) (b x) (c x) (d x)) := ⟨(ha.pair (hb.pair (hc.pair hd))).out⟩

def Rep.fieldsNatPair {f : X → NatPair} (p : Rep u f) :
    Rep u (fun x => ((f x).roof,(f x).l,(f x).r,(f x).line)) := ⟨p.out⟩

def Rep.NatPair_roof {f : X → NatPair} (p : Rep u f) :
    Rep u (fun x => (f x).roof) := p.fieldsNatPair.first
def Rep.NatPair_l {f : X → NatPair} (p : Rep u f) :
    Rep u (fun x => (f x).l) := p.fieldsNatPair.second.first
def Rep.NatPair_r {f : X → NatPair} (p : Rep u f) :
    Rep u (fun x => (f x).r) := p.fieldsNatPair.second.second.first
def Rep.NatPair_line {f : X → NatPair} (p : Rep u f) :
    Rep u (fun x => (f x).line) := p.fieldsNatPair.second.second.second

namespace Provider

def link (p : NumPlan) := Numerals.describe p.decode p.layout p.term

theorem link_eq (p : NumPlan) (n : Nat) :
    Numerals.describe p.decode (p.layoutAt n) p.term = link p :=
  Relate.ignore_port p.decode p.layout (fun i => n+i) p.term

def pair (p : NatPair) :=
  StockNatPairHistorical.pack p (Numerals.number (link p.l) (leftRoof p))
    (Numerals.number (link p.r) (rightRoof p))

theorem pair_eq {p : NatPair} {t : Tree} (e : p.solve k = some t) : t = pair p := by
  obtain ⟨l,r,a,b,eq,_⟩ := StockNatPairHistorical.exact e
  rw [eq,← Numerals.prepared a,← Numerals.prepared b,link_eq,link_eq]; rfl

end Provider

def Rep.Provider_link {p : X → NumPlan} (q : Rep u p) :
    Rep u (fun x => Provider.link (p x)) :=
  Rep.describe (ν:=fun x => (p x).decode)
    ((q.NumPlan_values.param Nat).List_getD (Rep.item u) Rep.E_zero) q.NumPlan_layout q.NumPlan_term

def Rep.NumPlan_value {p : X → NumPlan} (q : Rep u p) :
    Rep u (fun x => (p x).value) :=
  q.Provider_link.Term_value.change (fun _ => Numerals.value ..)

def Rep.StockNatPairHistorical_leftRoof {a : X → NatPair}
    (ha : Rep u a) :
    Rep u (fun x => StockNatPairHistorical.leftRoof (a x)) := by
  simp only [StockNatPairHistorical.leftRoof]
  assemble_words

def Rep.StockNatPairHistorical_rightRoof {a : X → NatPair}
    (ha : Rep u a) :
    Rep u (fun x => StockNatPairHistorical.rightRoof (a x)) := by
  simp only [StockNatPairHistorical.rightRoof]
  assemble_words

def Rep.StockNatPairHistorical_pack {a : X → NatPair} {b : X → Tree} {c : X → Tree}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => StockNatPairHistorical.pack (a x) (b x) (c x)) := by
  simp only [StockNatPairHistorical.pack]
  assemble_words

def Rep.Provider_pair {a : X → NatPair}
    (ha : Rep u a) :
    Rep u (fun x => Provider.pair (a x)) := by
  simp only [Provider.pair]
  assemble_words


#print axioms Provider.pair_eq
#print axioms Rep.Provider_pair
end StockSponsor.Static
