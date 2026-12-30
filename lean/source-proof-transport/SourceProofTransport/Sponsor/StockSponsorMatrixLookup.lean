import SourceProofTransport.Sponsor.StockSponsorMatrixLow
/-!
**Search terms** · set matrix term projection | first typed matching slot |
natural term recipe | raise invariance | immutable actual method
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

def Rep.seek [Pack A] {f : X → List A} (flag : X → A → Bool)
    (p : Rep u f) (q : Rep (fun z : A × X => encode (code z.1) (u z.2))
      (fun z => flag z.2 z.1)) :
    Rep u (fun x => (f x).find? (flag x)) := by
  let a := Rep.ofInput (id : (Bool × A) × Option A → (Bool × A) × Option A)
  have lanes := Rep.tabulate (fun x j => (flag x j,j)) p (q.pair (Rep.item u))
  have step := Rep.foldRight (fun h v => if h.1 then Option.some h.2 else v)
    (a.first.first.ifBit a.first.second.some a.second) lanes Rep.none
  exact step.change (by
    intro x
    induction f x with
    | nil => rfl
    | cons h t ih =>
      simp only [List.map_cons,List.foldr_cons,ih,List.find?_cons]
      cases flag x h <;> rfl)

def Rep.testKey {s t : X → SortTy} (p : Rep u s) (q : Rep u t)
    (i : Rep u v) (j : Rep u w) :
    Rep u (fun x => decide (s x = t x ∧ v x = w x)) :=
  (p.ifSort q (i.ifNat j Rep.Bool_true Rep.Bool_false) Rep.Bool_false).change (by
    intro x; by_cases e : s x = t x <;> by_cases d : v x = w x <;> simp [e,d])

namespace Matrix
open StockSealedRelationTermSelf (Desc NatTerm)

def index : Tm → Nat
  | .num _ => 0
  | .setVar _ i => i

def indexRules : TmRec.Rules (fun t (_ : Nat) => index t) where
  numCase _ _ := (Rep.K 0).finish
  setVarCase _ _ i := i.finish

def tagged (ns : List E) (a : NumTm) : NumPlan :=
  ⟨a,ns,ns.map fun x => ⟨x,0,.refl x⟩⟩

def lookup (h : View) (s : SortTy) (i : Nat) : D :=
  let q := h.slots.find? (fun p => decide (p.sort = s ∧ p.idx = i))
  (q.getD ⟨s,i,.self .zero⟩).d

def read (h : View) (s : SortTy) (a : Tm) : D :=
  if s = .nat then .term (Provider.link (tagged h.nums (Port.digit a))) else
    lookup h s (index a)

variable {v : View} {g : StockSetMatrixCov.Frame}

theorem High.tagged (h : High v g) (C : Br) (a : NumTm) :
    let t : NatTerm := ⟨a,g.numbers.map StockSetMatrixCov.NatPort.tag,
      g.numbers.map fun p => ⟨p.tag,C.length-p.tailDistance,.refl p.tag⟩⟩
    Relate.describeTerm t = Provider.link (Matrix.tagged v.nums a) := by
  intro t
  unfold Relate.describeTerm
  rw [← Relate.ignore_port _ _ (fun _ => 0)]
  simp only [t,List.map_map,Provider.link,Matrix.tagged,← h.numbers]
  rfl

theorem High.slot (h : High v g) {s : SortTy} {i : Nat} {p : StockSetMatrixCov.SetView}
    (e : g.views.find? (fun a => decide (a.sort = s ∧ a.index = i)) = some p) :
    lookup v s i = Relate.project p.d := by
  unfold lookup
  rw [← h.slots,List.find?_map]
  change ((g.views.find? (fun a => decide (a.sort = s ∧ a.index = i))).map
    project |>.getD _).d = _
  rw [e]; rfl

theorem High.term (h : High v g) {s : SortTy} {t : Tm} {C : Br} {x y : E} {d : Desc}
    (e : g.term s t C = some (x,y,d)) :
    x = Scope.term v.l t ∧ y = Scope.term v.r t ∧ Relate.project d = read v s t := by
  cases s <;> cases t <;> try contradiction
  case nat.num a =>
    simp only [StockSetMatrixCov.Frame.term] at e
    split at e
    case isFalse => contradiction
    rename_i eq
    cases e
    exact ⟨eq.1.trans (by rw [h.left]; rfl),eq.2.trans (by rw [h.right]; rfl),
      congrArg D.term (h.tagged C a)⟩
  case set.setVar s t i =>
    simp only [StockSetMatrixCov.Frame.term] at e
    split at e
    case isTrue => contradiction
    rename_i sy
    have st : s = t := Classical.byContradiction sy
    subst t
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at e
    obtain ⟨p,f,e⟩ := e
    split at e
    case isTrue => contradiction
    rename_i hit
    cases e
    simp only [not_or,ne_eq,Decidable.not_not] at hit
    rw [Relate.raise]
    rw [h.left,h.right] at hit
    exact ⟨hit.1,hit.2.1,(h.slot f).symm⟩

end Matrix

def Rep.Matrix_index {a : X → Tm} (p : Rep u a) :
    Rep u (fun x => Matrix.index (a x)) :=
  TmRec.applyAt indexRules p (Rep.K 0)

def Rep.Matrix_tagged {g : X → List E} {t : X → NumTm} (h : Rep u g) (q : Rep u t) :
    Rep u (fun x => Matrix.tagged (g x) (t x)) := by
  let a := Rep.item (A:=E) u
  exact q.NumPlan_mk h (Rep.tabulate _ h (a.Basis_mk (Rep.K 0) a.Line_refl))

def Rep.Matrix_lookup {h : X → View} {s : X → SortTy} (p : Rep u h) (q : Rep u s)
    (i : Rep u v) : Rep u (fun x => Matrix.lookup (h x) (s x) (v x)) := by
  let a := Rep.item (A:=Slot) u
  let f := a.Slot_sort.testKey (q.param Slot) a.Slot_idx (i.param Slot)
  exact ((Rep.seek _ p.View_slots f).getD (q.Slot_mk i Rep.E_zero.D_self)).Slot_d

def Rep.Matrix_read {a : X → View} {b : X → SortTy} {c : X → Tm}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) :
    Rep u (fun x => Matrix.read (a x) (b x) (c x)) := by
  unfold Matrix.read
  apply Rep.ifSort
  all_goals assemble_words


#print axioms High.term
#print axioms Rep.Matrix_read
end StockSponsor.Static
