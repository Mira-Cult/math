import SourceProofTransport.Source.StockLowerNatRead

/-! Exact rank-zero "there-and-back" diagonal descriptor from
pointwise Ext. It reuses an inert signed formula, not a second permit. -/
namespace StockLowerNatDiagonal
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockLowerNatRead StockLowerNatSupport
open StockPreparedNatPair StockBucketOrderedFill
open StockLinkedNumberTotal StockLocalNumberCheck

theorem closeGood {k : Nat} {C : Br} {x y : E} {v : NatView}
    (hk : 1 < k) (wf : well k C = true) (goal : neg (.number y) ∈ C)
    (sup : Supported k C y v.right)
    (ends : v.across.ends = (x,y)) (line : v.across.check k C = true) :
    ∃ t, closeView k .good x y C v = some t ∧ t.audit k C = true := by
  obtain ⟨t,at',aud⟩ := solveSome sup hk wf goal
  exact ⟨t,by simp [closeView,ends,line,at'],aud⟩

def readPrefix (x y : E) : Br :=
  [pos (.number y),pos (.eq x y),pos (.number x),pos (.conj (.number y) (.eq x y))]

def wrapRead (x y : E) (u : Tree) : Tree :=
  .andT (.number x) (.conj (.number y) (.eq x y)) (.andT (.number y) (.eq x y) u)

theorem readWrap {k : Nat} {C : Br} {x y : E} {u : Tree}
    (old : pos (.equality .nat x y) ∈ C) (check : u.check k (readPrefix x y ++ C) = true) :
    (wrapRead x y u).check k C = true := by
  exact andTChecked old (andTChecked (List.Mem.tail _ (List.Mem.head _)) check)

theorem exposeRead (x y : E) (C : Br) (i offset : Nat) (f : FinishNat)
    (row : C[offset+i]? = some (pos (.equality .nat x y))) :
    expose (.read x y i) offset C f =
      (f (readPrefix x y ++ C) (readView x y)).bind (fun u => some (wrapRead x y u)) := by
  have port : atPort C (offset+i) (pos (.equality .nat x y)) = true := decide_eq_true row
  unfold expose
  rw [ite_eq_left port]
  rfl

def there (x y : E) (i : Nat) : Desc := .trans (.sym (.read x y i)) (.read x y i)
def circleView (x y : E) : NatView :=
  ⟨.old y 4 (.refl y),.old y 0 (.refl y),.trans (.sym (.hyp x y)) (.hyp x y)⟩

theorem exposeThere (x y : E) (C : Br) (i : Nat) (f : FinishNat)
    (row : C[i]? = some (pos (.equality .nat x y))) :
    expose (there x y i) 0 C f =
      (f (readPrefix x y ++ (readPrefix x y ++ C)) (circleView x y)).bind
        (fun u => some (wrapRead x y (wrapRead x y u))) := by
  have row4 : (readPrefix x y ++ C)[4+i]? = some (pos (.equality .nat x y)) :=
    (hereOrOld (readPrefix x y) C i).trans row
  rw [there,expose.eq_6,expose.eq_5]
  rw [exposeRead x y C i 0 _ (by simpa only [Nat.zero_add] using row)]
  have count : 0 + ((readPrefix x y ++ C).length-C.length) = 4 := by
    simp [readPrefix] <;> omega
  rw [count,exposeRead x y (readPrefix x y ++ C) i 4 _ row4]
  have count' : (readPrefix x y ++ (readPrefix x y ++ C)).length -
      (readPrefix x y ++ C).length = 4 := by simp [readPrefix] <;> omega
  rw [count']
  change ((f _ (circleView x y)).bind (fun u => some (wrapRead x y u))).bind _ = _
  cases f (readPrefix x y ++ (readPrefix x y ++ C)) (circleView x y) <;> rfl

theorem roofWell {k : Nat} {C : Br} {x y : E}
    (wf : well k C = true) (h : pos (.equality .nat x y) ∈ C) :
      well k (readPrefix x y ++ C) = true := by
  have ty : OK k [] (.equality .nat x y) .fm := (well_iff.mp wf) _ h
  obtain ⟨nx,i⟩ := conjInv (show OK k [] (.conj (.number x) (.conj (.number y) (.eq x y))) .fm from ty)
  obtain ⟨ny,e⟩ := conjInv i
  exact wellPos (wellPos (wellPos (wellPos wf i) nx) e) ny

theorem thereMaterial {k : Nat} (x y : E) (C : Br) (i j : Nat) (hk : 1 < k)
    (wf : well k C = true) (yOK : OK k [] y (.obj 0))
    (src : C[i]? = some (pos (.equality .nat x y)))
    (dst : C[j]? = some (neg (.number y))) :
    let q : Request := ⟨.nat,.good,there x y i,C,j⟩
    ∃ t, prepare k q = some (.ready t) ∧ t.audit k C = true := by
  let P := readPrefix x y
  let F := P ++ (P ++ C)
  let q : Request := ⟨.nat,.good,there x y i,C,j⟩
  have b := memAt src
  have inP : pos (.equality .nat x y) ∈ P ++ C := List.mem_append_right _ b
  have wfF : well k F = true := roofWell (roofWell wf b) inP
  have goal : neg (.number y) ∈ F := List.mem_append_right _ (List.mem_append_right _ (memAt dst))
  have row0 : F[0]? = some (pos (.number y)) := rfl
  have line : (circleView x y).across.check k F = true := by
    have eqOld : pos (.eq x y) ∈ F := List.Mem.tail _ (List.Mem.head _)
    simp [circleView,Line.check,eqOld,Line.ends]
  have sup : Supported k F y (circleView x y).right :=
    .old y 0 (.refl y) row0 rfl (decide_eq_true yOK.check) yOK yOK
  obtain ⟨u,yes,audit⟩ := closeGood (x := y) hk wfF goal sup rfl line
  let t := wrapRead x y (wrapRead x y u)
  have check := readWrap b (readWrap inP (Bool.and_eq_true_iff.mp audit).2)
  have got : natRefute k q y y = some t := by
    change expose (there x y i) 0 C (fun C v => closeView k .good y y C v) = some t
    rw [exposeThere x y C i _ src]
    change (closeView k .good y y F (circleView x y)).bind _ = some t
    rw [yes]
    rfl
  have atDst : atPort C j (neg (.number y)) = true := decide_eq_true dst
  have endD : q.d.ends = some (y,y) := by simp [q,there,Desc.ends]
  refine ⟨t,?_,Bool.and_eq_true_iff.mpr ⟨wf,check⟩⟩
  change q.d.ends.bind (fun (a,b) => (StockSealedRelationTermSelf.goal q.sort q.mode a b).bind
    (fun u => if !(atPort q.roof q.negativePort (neg u)) then none
      else (natRefute k q a b).map Sketch.ready)) = some (.ready t)
  rw [endD, Option.bind_some]
  change (if !(atPort C j (neg (.number y))) then none else (natRefute k q y y).map Sketch.ready) =
    some (.ready t)
  simp [atDst,got]

end StockLowerNatDiagonal
