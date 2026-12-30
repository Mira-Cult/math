import SourceProofTransport.Sponsor.StockSponsorMatrixRoster
/-!
**Search terms** · initial covariance cells | original guard numbers |
target-relative indices | first successful selection | Nat subst frame |
actual induction line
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

instance : Pack GuardCell := ⟨fun z => code (z.sort,z.index,z.tag,z.fromTail)⟩

def Rep.GuardCell_mk {a : X → SortTy} {b : X → Nat} {c : X → E} {d : X → Nat}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => GuardCell.mk (a x) (b x) (c x) (d x)) := ⟨(ha.pair (hb.pair (hc.pair hd))).out⟩

def Rep.fieldsGuardCell {f : X → GuardCell} (p : Rep u f) :
    Rep u (fun x => ((f x).sort,(f x).index,(f x).tag,(f x).fromTail)) := ⟨p.out⟩

def Rep.GuardCell_sort {f : X → GuardCell} (p : Rep u f) :
    Rep u (fun x => (f x).sort) := p.fieldsGuardCell.first
def Rep.GuardCell_index {f : X → GuardCell} (p : Rep u f) :
    Rep u (fun x => (f x).index) := p.fieldsGuardCell.second.first
def Rep.GuardCell_tag {f : X → GuardCell} (p : Rep u f) :
    Rep u (fun x => (f x).tag) := p.fieldsGuardCell.second.second.first
def Rep.GuardCell_fromTail {f : X → GuardCell} (p : Rep u f) :
    Rep u (fun x => (f x).fromTail) := p.fieldsGuardCell.second.second.second

namespace Matrix

def guardRows (l : Scope) (c : Ctx) (B : Br) :=
  (ordered c).map fun p =>
    GuardCell.mk p.1 p.2.1 (Scope.names l p.1 p.2.1) (B.length-p.2.2)

def oldCell (gs : List GuardCell) (i : Nat) :=
  let g := (gs.find? fun g => decide (g.sort = SortTy.nat ∧ g.index = i)).getD
    ⟨.nat,i,.zero,0⟩
  selfCell g.tag g.fromTail

def rosterCells (l : Scope) (c : Ctx) (B : Br) :=
  (List.range (c.depth .nat)).map (oldCell (guardRows l c B))

def change (l : Scope) (c : Ctx) (B : Br) (x y : E) (C : Br) : View :=
  let here : Cell := ⟨selfBasis x (C.length-2),selfBasis y C.length,.hyp x y⟩
  ⟨false,l.hold .nat x,l.hold .nat y,here::rosterCells l c B,[],[]⟩

def induct (l : Scope) (c : Ctx) (B : Br) (x y : E) (C : Br) (d : Line) : View :=
  let n := C.length-2
  let here : Cell := ⟨selfBasis x n,⟨y,x,n,d⟩,d⟩
  ⟨false,l.hold .nat x,l.hold .nat y,here::rosterCells l c B,[],[]⟩

variable {r : Request}

theorem guard_eq (e : keys r = ordered r.context) :
    guardRows (Scope.trace r.scope) r.context r.target = old r := by
  unfold guardRows
  rw [← e,Scope.trace_eq,keys,List.map_filterMap,old]
  congr 1
  funext p
  cases h : p.coordinate <;> rfl

theorem cell_eq {i : Nat} {p : Cell} (h : cellRecipe r i = some p) :
    p = oldCell (old r) i := by
  simp only [cellRecipe,StockIndInitialNumbers.select,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,a,rfl⟩ := h
  rw [oldCell,a]; rfl

theorem roster_eq (e : keys r = ordered r.context) {cells : List Cell}
    (sel : (List.range (r.context.depth .nat)).mapM (cellRecipe r) = some cells) :
    cells = rosterCells (Scope.trace r.scope) r.context r.target := by
  rw [rosterCells,guard_eq e]
  have eq := map_result (g:=oldCell (old r)) (m:=id) sel (fun _ _ => cell_eq)
  simpa only [List.map_id] using eq

theorem moved (e : keys r = ordered r.context) {cells : List Cell}
    (sel : (List.range (r.context.depth .nat)).mapM (cellRecipe r) = some cells)
    (x y : E) (C : Br) :
    Low (change (Scope.trace r.scope) r.context r.target x y C)
      (StockNatChangeIngress.moved r x y C cells) := by
  constructor <;> simp only [change,StockNatChangeIngress.moved,Scope.hold_eq,Scope.trace_eq,roster_eq e sel]

theorem first (e : keys r = ordered r.context) {x y : E} {C : Br} {n : Nat}
    {H : StockNatMatrixCov.Frame} (h : StockNatEqSubstGeneric.frame r x y C n = some H) :
    Low (change (Scope.trace r.scope) r.context r.target x y C) H := by
  unfold StockNatEqSubstGeneric.frame at h
  change (if _ then none else ((List.range (r.context.depth .nat)).mapM (cellRecipe r)).bind
    (fun xs => some (StockNatChangeIngress.moved r x y C xs))) = some H at h
  split at h
  case isTrue => contradiction
  obtain ⟨_,a,b⟩ := Option.bind_eq_some_iff.mp h
  cases b
  exact moved e a _ _ _

theorem initial {q : StockIndMatrixEnvelope.Cov}
    (e : keys q.owner = ordered q.owner.context) {H : StockNatMatrixCov.Frame}
    (h : StockNatMatrixCov.initial q = some H) :
    Low (induct (Scope.trace q.owner.scope) q.owner.context q.owner.target
      q.left q.point q.roof q.line) H := by
  unfold StockNatMatrixCov.initial at h
  change (if _ then none else
    ((List.range (q.owner.context.depth .nat)).mapM (cellRecipe q.owner)).bind
      (fun xs => some (StockIndInitialGood.moved q.owner q xs))) = some H at h
  split at h
  case isTrue => contradiction
  obtain ⟨_,a,b⟩ := Option.bind_eq_some_iff.mp h
  cases b
  constructor <;> simp only [induct,StockIndInitialGood.moved,Scope.hold_eq,Scope.trace_eq,roster_eq e a]

end Matrix

def Rep.Matrix_guardRows {l : X → Scope} {c : X → Ctx} {g : X → Br}
    (p : Rep u l) (q : Rep u c) (a : Rep u g) :
    Rep u (fun x => Matrix.guardRows (l x) (c x) (g x)) := by
  let i := Rep.item (A:=Key) u
  exact Rep.tabulate _ q.Matrix_ordered (i.first.GuardCell_mk i.second.first
    ((p.param Key).Scope_names i.first i.second.first) ((a.length.param Key).diff i.second.second))

def Rep.Matrix_oldCell {gs : X → List GuardCell} (p : Rep u gs) (i : Rep u v) :
    Rep u (fun x => Matrix.oldCell (gs x) (v x)) := by
  let a := Rep.item (A:=GuardCell) u
  let f := a.GuardCell_sort.testKey Rep.sortNat a.GuardCell_index (i.param GuardCell)
  have g := (Rep.seek (fun x (a : GuardCell) => decide (a.sort = SortTy.nat ∧ a.index = v x)) p f).getD (Rep.sortNat.GuardCell_mk i Rep.E_zero (Rep.K 0))
  exact g.GuardCell_tag.StockNatMatrixCov_selfCell g.GuardCell_fromTail

def Rep.Matrix_rosterCells {l : X → Scope} {c : X → Ctx} {g : X → Br}
    (p : Rep u l) (q : Rep u c) (a : Rep u g) :
    Rep u (fun x => Matrix.rosterCells (l x) (c x) (g x)) :=
  Rep.tabulate _ (q.Ctx_depth Rep.sortNat).List_range
    (((p.Matrix_guardRows q a).param Nat).Matrix_oldCell (Rep.item u))

def Rep.Matrix_change {a : X → Scope} {b : X → Ctx} {c : X → Br} {d : X → E} {e : X → E} {f : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) (hf : Rep u f) :
    Rep u (fun x => Matrix.change (a x) (b x) (c x) (d x) (e x) (f x)) := by
  simp only [Matrix.change]
  assemble_words

def Rep.Matrix_induct {a : X → Scope} {b : X → Ctx} {c : X → Br} {d : X → E} {e : X → E} {f : X → Br} {g : X → Line}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) (hf : Rep u f) (hg : Rep u g) :
    Rep u (fun x => Matrix.induct (a x) (b x) (c x) (d x) (e x) (f x) (g x)) := by
  simp only [Matrix.induct]
  have num := hf.length.diff (Rep.K 2)
  have basis := he.SourceBasis_mk hd num hg
  apply Rep.View_mk
  all_goals assemble_words


#print axioms Matrix.initial
#print axioms Matrix.first
#print axioms Rep.Matrix_induct
end StockSponsor.Static
