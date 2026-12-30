import SourceProofTransport.Sponsor.StockSponsorMatrixFrame
/-!
**Search terms** · numerical covariance atoms | same signed Number line |
linked argument pair | reverse equality | guard method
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

open StockNatMatrixCov (scopedLine numPlan natEquality natMember)

def basis (v : View) (r : Bool) := v.cells.map fun p => if r then p.r else p.l

def plan (v : View) (C : Br) (t : NumTm) (r : Bool) : NumPlan :=
  let B := basis v r
  ⟨t,B.map Basis.value,B.map fun x => ⟨x.anchor,C.length-x.fromTail,x.line⟩⟩

def varLine (v : View) (i : Nat) :=
  (v.cells.map Cell.across).getD i (.refl .zero)

def line (v : View) := NumFold.fold (varLine v) (.refl .zero) Line.succ Line.add Line.mul

variable {g : StockNatMatrixCov.Frame} {v : View} {C : Br} {p : Patch.Draft}

theorem Low.line_eq (h : Low v g) {t : NumTm} {d : Line}
    (e : scopedLine g t = some d) : d = line v t := by
  induction t generalizing d with
  | var i =>
    rw [scopedLine] at e
    simp only [line,NumFold.fold,varLine,← h.cells,List.getD_eq_getElem?_getD,
      List.getElem?_map,e]
    rfl
  | zero => cases e; rfl
  | succ _ ih =>
    rw [scopedLine] at e
    obtain ⟨_,a,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [ih a]; rfl
  | add _ _ l r | mul _ _ l r =>
    simp only [scopedLine,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,a,_,b,rfl⟩ := e
    rw [l a,r b]; rfl

theorem Low.plan_eq (h : Low v g) (C : Br) (t : NumTm) (r : Bool) :
    numPlan g C t r = plan v C t r := by
  unfold numPlan
  rw [h.cells]; rfl

def arithmetic (v : View) (a b : NumTm) (C : Br) : Tree :=
  let x := Scope.numeral v.l a
  let y := Scope.numeral v.l b
  let lx := E.number x
  let ly := E.number y
  let e := E.eq x y
  let D := pos ly::pos e::pos lx::pos (.conj ly e)::C
  let d := Line.trans (.sym (line v a)) (.trans (.hyp x y) (line v b))
  .andT lx (.conj ly e) (.andT ly e
    (Provider.pair ⟨D,plan v D a true,plan v D b true,d⟩))

def member (v : View) (a : NumTm) (j : Nat) (C : Br) : Tree :=
  let R := Scope.names v.l .real j
  let x := Scope.numeral v.l a
  let y := Scope.numeral v.r a
  let z := E.equality .nat x y
  let ax := E.ap R x
  let ay := E.ap R y
  let f := E.arr ax ay
  let g := E.arr ay ax
  let pair := E.conj f g
  let B := StockEqSubstRealClass.pairBody .nat R
  let B' := E.plug x 1 B
  let D := pos (E.arr z pair) :: pos (.all 0 B') :: C
  let G := leftT z pair D
  let lower := Provider.pair ⟨G,plan v G a false,plan v G a true,line v a⟩
  let up := Tree.andT f g (impT ax ay (.clash R x) (.clash R y))
  .allT 0 (.all 0 B) x (.allT 0 B' y (impT z pair lower up))

theorem Low.eq_atom (h : Low v g) {a b : NumTm}
    (e : natEquality g a b C = some p) : Patch.render p = arithmetic v a b C := by
  simp only [natEquality,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at e
  obtain ⟨_,d,_,f,rfl⟩ := e
  simp only [Patch.andT_eq,Patch.request,h.line_eq d,h.line_eq f,h.plan_eq,h.left]
  rfl

theorem Low.mem_atom (h : Low v g) {a : NumTm} {j : Nat}
    (e : natMember g a j C = some p) : Patch.render p = member v a j C := by
  unfold natMember at e
  dsimp only at e
  split at e
  case isTrue => contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at e
  obtain ⟨_,d,rfl⟩ := e
  simp only [Patch.allT_eq,Patch.imply_T,Patch.request,Patch.andT_eq,Patch.literal,
    h.plan_eq,h.line_eq d,h.left,h.right]; rfl

end Matrix

variable {i : X → View} {b : X → Bool}

def Rep.Matrix_basis (p : Rep u i) (r : Rep u b) :
    Rep u (fun x => Matrix.basis (i x) (b x)) :=
  Rep.tabulate _ p.View_cells ((r.param Cell).ifBit
    (Rep.item (A:=Cell) u).Cell_r (Rep.item (A:=Cell) u).Cell_l)

def Rep.Matrix_plan {c : X → Br} {t : X → NumTm} (p : Rep u i) (q : Rep u c)
    (f : Rep u t) (r : Rep u b) :
    Rep u (fun x => Matrix.plan (i x) (c x) (t x) (b x)) := by
  have a := p.Matrix_basis r
  let b := Rep.item (A:=Basis) u
  exact f.NumPlan_mk (Rep.tabulate _ a b.SourceBasis_value) (Rep.tabulate _ a
    (b.SourceBasis_anchor.Basis_mk ((q.length.param Basis).diff b.SourceBasis_fromTail)
      b.SourceBasis_line))

def Rep.Matrix_varLine (p : Rep u i) (q : Rep u v) :
    Rep u (fun x => Matrix.varLine (i x) (v x)) :=
  (Rep.tabulate _ p.View_cells (Rep.item (A:=Cell) u).Cell_across).List_getD q Rep.E_zero.Line_refl

def Rep.Matrix_line {t : X → NumTm} (p : Rep u i) (q : Rep u t) :
    Rep u (fun x => Matrix.line (i x) (t x)) := by
  let a := Rep.ofInput (id : Line × Line → Line × Line)
  exact NumFold.read (fun x => Matrix.varLine (i x)) (.refl .zero) Line.succ Line.add Line.mul
    ((p.param Nat).Matrix_varLine (Rep.item u)) (Rep.ofInput (id : Line → Line)).Line_succ
    (a.first.Line_add a.second) (a.first.Line_mul a.second) q

def Rep.StockEqSubstRealClass_pairBody {a : X → SortTy} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => StockEqSubstRealClass.pairBody (a x) (b x)) := by
  simp only [StockEqSubstRealClass.pairBody]
  assemble_words

def Rep.Matrix_arithmetic {a : X → View} {b : X → NumTm} {c : X → NumTm} {d : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Matrix.arithmetic (a x) (b x) (c x) (d x)) := by
  simp only [Matrix.arithmetic]
  assemble_words

def Rep.SortTy_real : Rep u (fun _ => SortTy.real) := Rep.fixed _

def Rep.Matrix_member {a : X → View} {b : X → NumTm} {c : X → Nat} {d : X → Br}
    (ha : Rep u a) (hb : Rep u b) (hc : Rep u c) (hd : Rep u d) :
    Rep u (fun x => Matrix.member (a x) (b x) (c x) (d x)) := by
  simp only [Matrix.member]
  assemble_words

#print axioms Low.mem_atom
#print axioms Rep.Matrix_member
end StockSponsor.Static
