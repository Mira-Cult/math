import SourceProofTransport.Sponsor.StockSponsorNatPatch
/-!
**Search terms** · shared covariance frame | arithmetic and set literals |
mixed variance context capture | typed reversal | inherited descriptors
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

instance : Pack StockNatMatrixCov.Basis := ⟨fun z => code (z.value,z.anchor,z.fromTail,z.line)⟩

def Rep.SourceBasis_mk {a : X → E} {b : X → E} {c : X → Nat} {d : X → Line}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => StockNatMatrixCov.Basis.mk (a x) (b x) (c x) (d x)) := ⟨(ha.pair (hb.pair (hc.pair hd))).out⟩

def Rep.fieldsSourceBasis {f : X → StockNatMatrixCov.Basis} (p : Rep u f) :
    Rep u (fun x => ((f x).value,(f x).anchor,(f x).fromTail,(f x).line)) := ⟨p.out⟩

def Rep.SourceBasis_value {f : X → StockNatMatrixCov.Basis} (p : Rep u f) :
    Rep u (fun x => (f x).value) := p.fieldsSourceBasis.first
def Rep.SourceBasis_anchor {f : X → StockNatMatrixCov.Basis} (p : Rep u f) :
    Rep u (fun x => (f x).anchor) := p.fieldsSourceBasis.second.first
def Rep.SourceBasis_fromTail {f : X → StockNatMatrixCov.Basis} (p : Rep u f) :
    Rep u (fun x => (f x).fromTail) := p.fieldsSourceBasis.second.second.first
def Rep.SourceBasis_line {f : X → StockNatMatrixCov.Basis} (p : Rep u f) :
    Rep u (fun x => (f x).line) := p.fieldsSourceBasis.second.second.second

instance : Pack Cell := ⟨fun z => code (z.l,z.r,z.across)⟩

def Rep.Cell_mk {a : X → StockNatMatrixCov.Basis} {b : X → StockNatMatrixCov.Basis} {c : X → Line}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Cell.mk (a x) (b x) (c x)) := ⟨(ha.pair (hb.pair hc)).out⟩

def Rep.fieldsCell {f : X → Cell} (p : Rep u f) :
    Rep u (fun x => ((f x).l,(f x).r,(f x).across)) := ⟨p.out⟩

def Rep.Cell_l {f : X → Cell} (p : Rep u f) :
    Rep u (fun x => (f x).l) := p.fieldsCell.first
def Rep.Cell_r {f : X → Cell} (p : Rep u f) :
    Rep u (fun x => (f x).r) := p.fieldsCell.second.first
def Rep.Cell_across {f : X → Cell} (p : Rep u f) :
    Rep u (fun x => (f x).across) := p.fieldsCell.second.second

namespace Matrix
structure Slot where
  sort : SortTy
  idx : Nat
  d : D

instance : Pack Slot := ⟨fun z => code (z.sort,z.idx,z.d)⟩
end Matrix

open Matrix

def Rep.Slot_mk {a : X → SortTy} {b : X → Nat} {c : X → D}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Slot.mk (a x) (b x) (c x)) := ⟨(ha.pair (hb.pair hc)).out⟩

def Rep.fieldsSlot {f : X → Slot} (p : Rep u f) :
    Rep u (fun x => ((f x).sort,(f x).idx,(f x).d)) := ⟨p.out⟩

def Rep.Slot_sort {f : X → Slot} (p : Rep u f) :
    Rep u (fun x => (f x).sort) := p.fieldsSlot.first
def Rep.Slot_idx {f : X → Slot} (p : Rep u f) :
    Rep u (fun x => (f x).idx) := p.fieldsSlot.second.first
def Rep.Slot_d {f : X → Slot} (p : Rep u f) :
    Rep u (fun x => (f x).d) := p.fieldsSlot.second.second

namespace Matrix
structure View where
  high : Bool
  l : Scope
  r : Scope
  cells : List Cell
  nums : List E
  slots : List Slot

instance : Pack View := ⟨fun z => code (z.high,z.l,z.r,z.cells,z.nums,z.slots)⟩
end Matrix

open Matrix

def Rep.View_mk {a : X → Bool} {b : X → Scope} {c : X → Scope} {d : X → List Cell} {e : X → List E} {f : X → List Slot}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) (hf : Rep u f) :
    Rep u (fun x => View.mk (a x) (b x) (c x) (d x) (e x) (f x)) := ⟨(ha.pair (hb.pair (hc.pair (hd.pair (he.pair hf))))).out⟩

def Rep.fieldsView {f : X → View} (p : Rep u f) :
    Rep u (fun x => ((f x).high,(f x).l,(f x).r,(f x).cells,(f x).nums,(f x).slots)) := ⟨p.out⟩

def Rep.View_high {f : X → View} (p : Rep u f) :
    Rep u (fun x => (f x).high) := p.fieldsView.first
def Rep.View_l {f : X → View} (p : Rep u f) :
    Rep u (fun x => (f x).l) := p.fieldsView.second.first
def Rep.View_r {f : X → View} (p : Rep u f) :
    Rep u (fun x => (f x).r) := p.fieldsView.second.second.first
def Rep.View_cells {f : X → View} (p : Rep u f) :
    Rep u (fun x => (f x).cells) := p.fieldsView.second.second.second.first
def Rep.View_nums {f : X → View} (p : Rep u f) :
    Rep u (fun x => (f x).nums) := p.fieldsView.second.second.second.second.first
def Rep.View_slots {f : X → View} (p : Rep u f) :
    Rep u (fun x => (f x).slots) := p.fieldsView.second.second.second.second.second

namespace Matrix

def Slot.reverse (p : Slot) : Slot := ⟨p.sort,p.idx,.flip p.d⟩
def Slot.shift (p : Slot) (s : SortTy) : Slot :=
  if p.sort = s then ⟨p.sort,p.idx+1,p.d⟩ else p

def twist (u : Cell) : Cell := ⟨u.r,u.l,.sym u.across⟩

def View.rev (h : View) : View :=
  ⟨h.high,h.r,h.l,h.cells.map twist,h.nums,h.slots.map Slot.reverse⟩

def View.push (h : View) (s : SortTy) (x : E) (C : Br) (i : Nat) : View :=
  let tail := C.length - i
  let cells := if s = .nat then selfCell x tail :: h.cells else h.cells
  let nums := if s = .nat then x :: h.nums else h.nums
  let after := h.slots.map fun p => p.shift s
  let slots := if s = .nat then after else ⟨s,0,.read x x⟩::after
  ⟨h.high,h.l.hold s x,h.r.hold s x,cells,nums,slots⟩

def project (a : StockSetMatrixCov.SetView) : Slot := ⟨a.sort,a.index,Relate.project a.d⟩

structure Low (h : View) (g : StockNatMatrixCov.Frame) : Prop where
  flag : h.high = false
  left : g.namesL = Scope.names h.l
  right : g.namesR = Scope.names h.r
  cells : g.numbers = h.cells

structure High (h : View) (g : StockSetMatrixCov.Frame) : Prop where
  flag : h.high = true
  left : g.namesL = Scope.names h.l
  right : g.namesR = Scope.names h.r
  numbers : g.numbers.map StockSetMatrixCov.NatPort.tag = h.nums
  slots : g.views.map project = h.slots

theorem Low.swap {v : View} {g : StockNatMatrixCov.Frame} (e : Low v g) :
    Low v.rev g.rev :=
  ⟨e.flag,e.right,e.left,congrArg (List.map twist) e.cells⟩

theorem Low.fresh {v : View} {g : StockNatMatrixCov.Frame} (e : Low v g)
    (s : SortTy) (x : E) (C : Br) (i : Nat) :
    Low (v.push s x C i) (g.enter s x C i) := by
  constructor <;> simp only [StockNatMatrixCov.Frame.enter,View.push,Scope.hold_eq,
    e.flag,e.left,e.right,e.cells]

theorem High.swap {v : View} {g : StockSetMatrixCov.Frame} (e : High v g) :
    High v.rev g.rev := by
  refine ⟨e.flag,e.right,e.left,e.numbers,?_⟩
  simp only [StockSetMatrixCov.Frame.rev,View.rev,← e.slots,List.map_map]
  rfl

theorem High.fresh {v : View} {g : StockSetMatrixCov.Frame} (e : High v g)
    (s : SortTy) (x : E) (C : Br) (i : Nat) :
    High (v.push s x C i) (g.enter s x C i) := by
  have eq : (g.views.map fun a => if a.sort = s then {a with index := a.index+1} else a).map
      project = v.slots.map (fun p => p.shift s) := by
    rw [← e.slots,List.map_map,List.map_map]
    congr 1
    funext a
    simp only [Function.comp_apply,Slot.shift,project]
    by_cases j : a.sort = s <;> simp [j]
  cases s <;> constructor <;>
    simp [StockSetMatrixCov.Frame.enter,View.push,Scope.hold_eq,e.flag,e.left,e.right,e.numbers,eq]
  rfl

end Matrix

def Rep.StockNatMatrixCov_selfBasis {x : X → E} (h : Rep u x) (i : Rep u v) :
    Rep u (fun a => selfBasis (x a) (v a)) := h.SourceBasis_mk h i h.Line_refl

def Rep.StockNatMatrixCov_selfCell {a : X → E} {b : X → Nat}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => StockNatMatrixCov.selfCell (a x) (b x)) := by
  simp only [StockNatMatrixCov.selfCell]
  assemble_words

def Rep.Slot_reverse {a : X → Slot}
    (ha : Rep u a) :
    Rep u (fun x => Slot.reverse (a x)) := by
  simp only [Slot.reverse]
  assemble_words

def Rep.Slot_shift {a : X → Slot} {b : X → SortTy}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => Slot.shift (a x) (b x)) := by
  unfold Slot.shift
  apply Rep.ifSort
  all_goals assemble_words

def Rep.Matrix_twist {a : X → Cell}
    (ha : Rep u a) :
    Rep u (fun x => Matrix.twist (a x)) := by
  simp only [Matrix.twist]
  assemble_words


def Rep.View_rev {h : X → View} (p : Rep u h) :
    Rep u (fun x => (h x).rev) :=
  p.View_high.View_mk p.View_r p.View_l
    (Rep.tabulate _ p.View_cells (Rep.item (A:=Cell) u).Matrix_twist)
    p.View_nums (Rep.tabulate _ p.View_slots (Rep.item (A:=Slot) u).Slot_reverse)

def Rep.View_push {h : X → View} {s : X → SortTy} {z : X → E} {c : X → Br}
    (p : Rep u h) (q : Rep u s) (a : Rep u z) (b : Rep u c) (i : Rep u v) :
    Rep u (fun x => (h x).push (s x) (z x) (c x) (v x)) := by
  have after := Rep.tabulate (fun x (l : Slot) => l.shift (s x)) p.View_slots
    ((Rep.item (A:=Slot) u).Slot_shift (q.param Slot))
  refine p.View_high.View_mk (p.View_l.Scope_hold q a) (p.View_r.Scope_hold q a) ?_ ?_ ?_
  · exact q.ifSort Rep.sortNat
      ((a.StockNatMatrixCov_selfCell (b.length.diff i)).cons p.View_cells) p.View_cells
  · exact q.ifSort Rep.sortNat (a.cons p.View_nums) p.View_nums
  · exact q.ifSort Rep.sortNat after ((q.Slot_mk (Rep.K 0) (a.D_read a)).cons after)

#print axioms High.fresh
#print axioms Rep.View_push
end StockSponsor.Static
