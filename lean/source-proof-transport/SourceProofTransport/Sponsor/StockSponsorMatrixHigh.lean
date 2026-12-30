import SourceProofTransport.Sponsor.StockSponsorMatrixLookup
/-!
**Search terms** · actual set matrix covariance | relation EqSubst |
ordered literal atom | membership method | preserved full descriptor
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

namespace Matrix

open StockSealedRelationTermSelf (Sketch)
open StockSetMatrixCov (setEquality setMember)
open Relate (solve render)

def equality (v : View) (s : SortTy) (a b : Tm) (C : Br) : Tree :=
  let x := Scope.term v.l a
  let y := Scope.term v.l b
  let d := D.chain (.flip (read v s a)) (.chain (.read x y) (read v s b))
  solve false s ⟨d,false,C⟩

def moving (v : View) (s : SortTy) (a b : Tm) (C : Br) : Tree :=
  let x := Scope.term v.l a
  let y := Scope.term v.r a
  let Y := Scope.term v.r b
  let q := read v s a
  let p := read v (.set s) b
  let link : Relate.Link := ⟨x,y,q,false,C⟩
  plugTree (Relate.travel (solve false s) s p link) (.clash Y y)

variable {v : View} {g : StockSetMatrixCov.Frame} {s : SortTy} {a b : Tm}
  {C : Br} {i j : Nat} {p : Sketch}

theorem High.eq_atom (h : High v g) (e : setEquality g s a b C i j = some p) :
    render (solve false) p = equality v s a b C := by
  simp only [setEquality,Option.bind_eq_bind,Option.bind_eq_some_iff] at e
  obtain ⟨⟨x,u,d⟩,da,⟨y,w,f⟩,db,e⟩ := e
  split at e
  case isTrue => contradiction
  cases e
  obtain ⟨rfl,rfl,ea⟩ := h.term da
  obtain ⟨rfl,rfl,eb⟩ := h.term db
  simp only [render,Relate.demand,Relate.project,ea,eb]
  rfl

theorem High.mem_atom (h : High v g) (e : setMember g s a b C = some p) :
    render (solve false) p = moving v s a b C := by
  simp only [setMember,Option.bind_eq_bind,Option.bind_eq_some_iff] at e
  obtain ⟨⟨x,y,d⟩,da,⟨_,Y,f⟩,db,e⟩ := e
  obtain ⟨rfl,rfl,ea⟩ := h.term da
  obtain ⟨rfl,rfl,eb⟩ := h.term db
  obtain ⟨_,tt,eq⟩ := Relate.travel_eq (solve false) e
  cases tt
  rw [eq,ea,eb]; rfl

def tyRules : TmRec.Rules (fun t (_ : Nat) => t.ty) where
  numCase _ _ := Rep.sortNat.finish
  setVarCase _ s _ := s.sortSet.finish

def highEq (v : View) (s : SortTy) (a b : Tm) (C : Br) : Tree :=
  let A := Scope.expression v.l (.eq s a b)
  if A = Scope.expression v.r (.eq s a b) then StockCanonicalSpec.identity A C
  else equality v s a b C

def highMem (v : View) (s : SortTy) (a b : Tm) (C : Br) : Tree :=
  let A := Scope.expression v.l (.mem s a b)
  if A = Scope.expression v.r (.mem s a b) then StockCanonicalSpec.identity A C
  else moving v s a b C

def fits (s : SortTy) (a b : Tm) (t : SortTy) :=
  if s = .nat then if a.ty = .nat then if b.ty = t then true else false else false else false

def lowEq (v : View) (s : SortTy) (a b : Tm) (C : Br) : Tree :=
  if fits s a b .nat then arithmetic v (Port.digit a) (Port.digit b) C
  else StockCanonicalSpec.identity (Scope.expression v.l (.eq s a b)) C

def lowMem (v : View) (s : SortTy) (a b : Tm) (C : Br) : Tree :=
  if fits s a b .real then member v (Port.digit a) (index b) C
  else StockCanonicalSpec.identity (Scope.expression v.l (.mem s a b)) C

def eq (v : View) (s : SortTy) (a b : Tm) (C : Br) : Tree :=
  if v.high then highEq v s a b C else lowEq v s a b C

def mem (v : View) (s : SortTy) (a b : Tm) (C : Br) : Tree :=
  if v.high then highMem v s a b C else lowMem v s a b C

end Matrix

def Rep.Tm_ty {a : X → Tm} (p : Rep u a) :
    Rep u (fun x => (a x).ty) :=
  TmRec.applyAt Matrix.tyRules p (Rep.K 0)

def Rep.Matrix_equality {a : X → View} {b : X → SortTy} {c : X → Tm} {d : X → Tm} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Matrix.equality (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Matrix.equality]
  assemble_words

def Rep.Matrix_moving {a : X → View} {b : X → SortTy} {c : X → Tm} {d : X → Tm} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Matrix.moving (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Matrix.moving]
  assemble_words

def Rep.Matrix_fits {a : X → SortTy} {b : X → Tm} {c : X → Tm} {d : X → SortTy}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Matrix.fits (a x) (b x) (c x) (d x)) := by
  unfold Matrix.fits
  refine ha.ifSort Rep.sortNat (hb.Tm_ty.ifSort Rep.sortNat
    (hc.Tm_ty.ifSort hd Rep.Bool_true Rep.Bool_false) Rep.Bool_false) Rep.Bool_false

def Rep.Matrix_highEq {a : X → View} {b : X → SortTy} {c : X → Tm} {d : X → Tm} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Matrix.highEq (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Matrix.highEq]
  apply Rep.ifE
  all_goals assemble_words

def Rep.Matrix_highMem {a : X → View} {b : X → SortTy} {c : X → Tm} {d : X → Tm} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Matrix.highMem (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Matrix.highMem]
  apply Rep.ifE
  all_goals assemble_words

def Rep.Matrix_lowEq {a : X → View} {b : X → SortTy} {c : X → Tm} {d : X → Tm} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Matrix.lowEq (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Matrix.lowEq]
  apply Rep.ifBit
  all_goals assemble_words

def Rep.Matrix_lowMem {a : X → View} {b : X → SortTy} {c : X → Tm} {d : X → Tm} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Matrix.lowMem (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Matrix.lowMem]
  apply Rep.ifBit
  all_goals assemble_words

def Rep.Matrix_eq {a : X → View} {b : X → SortTy} {c : X → Tm} {d : X → Tm} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Matrix.eq (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Matrix.eq]
  apply Rep.ifBit
  all_goals assemble_words

def Rep.Matrix_mem {a : X → View} {b : X → SortTy} {c : X → Tm} {d : X → Tm} {e : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) (he : Rep u e) :
    Rep u (fun x => Matrix.mem (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Matrix.mem]
  apply Rep.ifBit
  all_goals assemble_words


#print axioms High.mem_atom
#print axioms Rep.Matrix_mem
end StockSponsor.Static
