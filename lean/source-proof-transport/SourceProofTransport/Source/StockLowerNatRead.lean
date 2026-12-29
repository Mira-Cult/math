import SourceProofTransport.Source.StockLowerNatSupport
import SourceProofTransport.Source.StockBucketTinyProof

/-! Checked rank-zero relation material through the actual Desc.read
corridor. Scope remains attached to exact indexed interpreted positions. -/
namespace StockLowerNatRead
open Z3Source RichGentzen RichGentzen.Signed StockSealedRelationTermSelf
open StockLowerNatSupport StockPreparedNatPair StockLocalNumberCheck
open StockTesterGoodGuards StockLinkedNumberTotal

def closeView (k : Nat) (m : Mode) (x y : E) (C : Br) (v : NatView) : Option Tree := do
  if v.across.ends ≠ (x,y) ∨ ¬ v.across.check k C then none else
  match m with
  | .good => v.right.solve k y C
  | .relation =>
    let nx := E.number x
    let ny := E.number y
    let e := E.eq x y
    let p ← (v.left.raise 1).solve k x (neg nx::C)
    let q ← (v.right.raise 2).solve k y (neg ny::neg (.conj ny e)::C)
    return .andF nx (.conj ny e) p (.andF ny e q (.clashE v.across))

theorem closeRel {k : Nat} {C : Br} {x y : E} {v : NatView}
    (hk : 1 < k) (wellC : well k C = true) (slot : neg (.equality .nat x y) ∈ C)
    (a : Supported k C x v.left) (b : Supported k C y v.right)
    (ends : v.across.ends = (x,y)) (line : v.across.check k C = true) :
    ∃ u, closeView k .relation x y C v = some u ∧ u.audit k C = true := by
  let nx := E.number x
  let ny := E.number y
  let e := E.eq x y
  let I := E.conj ny e
  obtain ⟨nxOK,iOK⟩ := conjInv (show OK k [] (.conj nx I) .fm from atFormula wellC slot)
  obtain ⟨nyOK,_⟩ := conjInv (show OK k [] (.conj ny e) .fm from iOK)
  obtain ⟨l,el,aL⟩ := solveSome (added [neg nx] a) hk (wellNeg wellC nxOK) (List.Mem.head _)
  obtain ⟨r,er,aR⟩ := solveSome (added [neg ny,neg I] b) hk (wellNeg (wellNeg wellC iOK) nyOK)
    (List.Mem.head _)
  have eq : (Tree.clashE v.across).check k (neg e::neg I::C) = true := by
    have hl : v.across.check k (neg e::neg I::C) = true :=
      lineMono v.across (fun z hz => List.Mem.tail _ (List.Mem.tail _ hz)) line
    simp only [Tree.check,hl,ends,Bool.true_and]
    exact decide_eq_true (show neg e ∈ neg e::neg I::C from List.Mem.head _)
  have cL := (Bool.and_eq_true_iff.mp aL).2
  have cR := (Bool.and_eq_true_iff.mp aR).2
  let out := Tree.andF nx I l (.andF ny e r (.clashE v.across))
  have checked : out.check k C = true :=
    andFChecked slot cL (andFChecked (List.Mem.head _) cR eq)
  have au : out.audit k C = true := Bool.and_eq_true_iff.mpr ⟨wellC,checked⟩
  refine ⟨out,?_,au⟩
  have el' : (v.left.raise 1).solve k x (neg nx::C) = some l := el
  have er' : (v.right.raise 2).solve k y (neg ny::neg I::C) = some r := er
  simp [closeView,ends,line,el',er',out,nx,ny,I,e]

def openRead (x y : E) (C : Br) : Br :=
  [pos (.number y),pos (.eq x y),pos (.number x),pos (.conj (.number y) (.eq x y))] ++ C

def readView (x y : E) : NatView :=
  ⟨.old x 2 (.refl x),.old y 0 (.refl y),.hyp x y⟩

theorem wellPos {k : Nat} {C : Br} {x : E}
    (wf : well k C = true) (h : OK k [] x .fm) : well k (pos x::C) = true := by
  change (decide (x.kind k [] = some .fm) && well k C) = true
  simp [h.check,wf]

theorem readMaterial {k : Nat} (x y : E) (C : Br) (i j : Nat)
    (hk : 1 < k) (wf : well k C = true)
    (xOK : OK k [] x (.obj 0)) (yOK : OK k [] y (.obj 0))
    (src : C[i]? = some (pos (.equality .nat x y)))
    (dst : C[j]? = some (neg (.equality .nat x y))) :
    let r : Request := ⟨.nat,.relation,.read x y i,C,j⟩
    ∃ u, prepare k r = some (.ready u) ∧ u.audit k C = true := by
  let r : Request := ⟨.nat,.relation,.read x y i,C,j⟩
  let nx := E.number x
  let ny := E.number y
  let e := E.eq x y
  let I := E.conj ny e
  let D := openRead x y C
  let Q := readView x y
  have old : pos (.equality .nat x y) ∈ C := memAt src
  have negOld : neg (.equality .nat x y) ∈ C := memAt dst
  obtain ⟨nxOK,iOK⟩ := conjInv (show OK k [] (.conj nx I) .fm from atFormula wf negOld)
  obtain ⟨nyOK,eOK⟩ := conjInv (show OK k [] (.conj ny e) .fm from iOK)
  have wfD : well k D = true := wellPos (wellPos (wellPos (wellPos wf iOK) nxOK) eOK) nyOK
  have ax : Supported k D x Q.left := .old x 2 (.refl x) rfl rfl (decide_eq_true xOK.check) xOK xOK
  have by' : Supported k D y Q.right := .old y 0 (.refl y) rfl rfl (decide_eq_true yOK.check) yOK yOK
  have eqLine : Q.across.check k D = true :=
    decide_eq_true (show pos e ∈ D from List.Mem.tail _ (List.Mem.head _))
  have negative : neg (.equality .nat x y) ∈ D := List.mem_append_right _ negOld
  obtain ⟨u,job,audit⟩ := closeRel hk wfD negative ax by' rfl eqLine
  let out := Tree.andT nx I (.andT ny e u)
  have checked : out.check k C = true :=
    andTChecked old (andTChecked (List.Mem.tail _ (List.Mem.head _)) (Bool.and_eq_true_iff.mp audit).2)
  have received : natRefute k r x y = some out := by
    have select : atPort C i (pos (.equality .nat x y)) = true := decide_eq_true src
    change expose (.read x y i) 0 C (fun C v => closeView k .relation x y C v) = some out
    unfold expose
    change (if atPort C (0+i) (pos (.equality .nat x y)) then
        (closeView k .relation x y D Q).bind (fun p => some (Tree.andT nx I (.andT ny e p)))
      else none) = some out
    simp [select,job,out]
  refine ⟨out,?_,Bool.and_eq_true_iff.mpr ⟨wf,checked⟩⟩
  have place : atPort C j (neg (.equality .nat x y)) = true := decide_eq_true dst
  unfold prepare
  change (if !(atPort C j (neg (.equality .nat x y))) then none else
    (natRefute k r x y).map Sketch.ready) = some (.ready out)
  simp [place,received]

end StockLowerNatRead
