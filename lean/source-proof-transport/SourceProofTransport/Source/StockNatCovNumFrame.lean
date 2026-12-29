import SourceProofTransport.Source.StockNatMatrixLineTotal
import SourceProofTransport.Source.StockNatCovAtoms

/-! Original arithmetic cells remain at their exact from-tail positions
under all passive logical scope extensions. Flip reverses the line,
not the two inherited Number donors. -/
namespace StockNatCovNumFrame
open Z3Source RichGentzen RichGentzen.Signed StockNatMatrixCov
open StockNatMatrixLineTotal StockPreparedNatPair StockLocalNumberCheck

structure BasisOK (k : Nat) (C : Br) (b : Basis) : Prop where
  live : 0 < b.fromTail ∧ b.fromTail ≤ C.length
  whereAt : C[C.length-b.fromTail]? = some (pos (.number b.anchor))
  move : b.line.check k C = true
  edges : b.line.ends = (b.anchor,b.value)
  home : OK k [] b.anchor (.obj 0)
  dest : OK k [] b.value (.obj 0)

structure CellOK (k : Nat) (C : Br) (H : Frame) (i : Nat) (p : Cell) : Prop where
  left : BasisOK k C p.l
  right : BasisOK k C p.r
  lhs : p.l.value = H.namesL .nat i
  rhs : p.r.value = H.namesR .nat i
  move : p.across.check k C = true
  ends : p.across.ends = (p.l.value,p.r.value)

def NumFrame (k : Nat) (C : Br) (H : Frame) (n : Nat) : Prop :=
  ∀ i, i < n → ∃ b, H.numbers[i]? = some b ∧ CellOK k C H i b

theorem indexCarry {α : Type} (P C : List α) {tail : Nat} (cap : tail ≤ C.length) :
    (P++C)[(P++C).length-tail]? = C[C.length-tail]? := by
  have number : (P++C).length-tail = P.length+(C.length-tail) := by
    simp only [List.length_append]
    omega
  rw [number,hereOrOld]

theorem BasisOK.later {k : Nat} {C : Br} {b : Basis} (h : BasisOK k C b) (P : Br) :
    BasisOK k (P++C) b :=
  ⟨⟨h.live.1,by have E := h.live.2; simp only [List.length_append]; omega⟩,
    (indexCarry P C h.live.2).trans h.whereAt,
    lineMono b.line (fun _ hx => List.mem_append_right _ hx) h.move,h.edges,h.home,h.dest⟩

theorem NumFrame.prefix {k n : Nat} {C : Br} {H : Frame} (h : NumFrame k C H n) (P : Br) :
    NumFrame k (P++C) H n := by
  intro i hi
  obtain ⟨b,loc,v⟩ := h i hi
  exact ⟨b,loc,⟨v.left.later P,v.right.later P,v.lhs,v.rhs,
    lineMono b.across (fun _ hx => List.mem_append_right _ hx) v.move,v.ends⟩⟩

theorem NumFrame.rev {k n : Nat} {C : Br} {H : Frame} (h : NumFrame k C H n) :
    NumFrame k C H.rev n := by
  intro i hi
  obtain ⟨b,loc,v⟩ := h i hi
  refine ⟨⟨b.r,b.l,.sym b.across⟩,?_,v.right,v.left,v.rhs,v.lhs,v.move,?_⟩
  · simp [Frame.rev,List.getElem?_map,loc]
  · simp only [Line.ends,v.ends]

theorem NumFrame.uses {k n : Nat} {C : Br} {H : Frame} (h : NumFrame k C H n) (a : NumTm)
    (bound : ∀ i ∈ StockScopedNumber.uses a, i < n) : UsesHit k C H a := by
  intro i use
  obtain ⟨b,loc,v⟩ := h i (bound i use)
  exact ⟨b,loc,by rw [v.ends,v.lhs,v.rhs],v.move⟩

theorem NumFrame.basis {k n : Nat} {C : Br} {H : Frame} (h : NumFrame k C H n) (a : NumTm)
    (bound : ∀ i ∈ StockScopedNumber.uses a, i < n) (right : Bool) :
    Base k (numPlan H C a right) C := by
  intro i use
  obtain ⟨b,loc,v⟩ := h i (bound i use)
  let q := if right then b.r else b.l
  have ck : BasisOK k C q := by cases right; exact v.left; exact v.right
  let usable : StockScopedLinkedNumber.Basis := ⟨q.anchor,C.length-q.fromTail,q.line⟩
  have dx : (numPlan H C a right).decode .nat i = q.value := by
    simp [numPlan,NumPlan.decode,q,List.getD_eq_getElem?_getD,List.getElem?_map,loc]
  exact ⟨usable,by simp [numPlan,List.getElem?_map,loc,usable,q],ck.whereAt,ck.move,
    by rw [dx]; exact ck.edges,ck.home,by rw [dx]; exact ck.dest⟩

theorem NumFrame.decodeAt {k n : Nat} {H : Frame} {C : Br} (h : NumFrame k C H n)
    {i : Nat} (hi : i < n) (a : NumTm) (rev : Bool) :
    (numPlan H C a rev).decode .nat i = (if rev then H.namesR .nat i else H.namesL .nat i) := by
  obtain ⟨b,loc,v⟩ := h i hi
  cases rev
  · simpa [numPlan,NumPlan.decode,List.getD_eq_getElem?_getD,List.getElem?_map,loc] using v.lhs
  · simpa [numPlan,NumPlan.decode,List.getD_eq_getElem?_getD,List.getElem?_map,loc] using v.rhs

theorem numDepends {ν μ : Names} (u : NumTm) (h : ∀ i ∈ StockScopedNumber.uses u, ν .nat i = μ .nat i) :
    num ν u = num μ u := by
  induction u with
  | var i => exact h i (List.Mem.head _)
  | zero => rfl
  | succ a ih => exact congrArg E.succ (ih h)
  | add a b il ir =>
    change E.add (num ν a) (num ν b) = E.add (num μ a) (num μ b)
    rw [il (fun j z => h j (List.mem_append_left _ z)),ir (fun j z => h j (List.mem_append_right _ z))]
  | mul a b il ir =>
    change E.mul (num ν a) (num ν b) = E.mul (num μ a) (num μ b)
    rw [il (fun j z => h j (List.mem_append_left _ z)),ir (fun j z => h j (List.mem_append_right _ z))]

theorem NumFrame.values {k n : Nat} {C : Br} {H : Frame} (h : NumFrame k C H n) (a : NumTm)
    (bound : ∀ i ∈ StockScopedNumber.uses a, i < n) (right : Bool) :
    (numPlan H C a right).value = num (if right then H.namesR else H.namesL) a :=
  numDepends a (fun i use => by cases right <;> exact h.decodeAt (bound i use) a _)


theorem selfOkay {k : Nat} {C : Br} {w : E} {p : Nat}
    (fit : OK k [] w (.obj 0)) (lt : p < C.length)
    (at' : C[p]? = some (pos (.number w))) :
    BasisOK k C (selfBasis w (C.length-p)) := by
  have exactIndex : C.length-(C.length-p) = p := by omega
  have good : 0 < C.length-p ∧ C.length-p ≤ C.length := ⟨by omega,Nat.sub_le _ _⟩
  exact ⟨good,by simpa only [selfBasis,exactIndex] using at',
    decide_eq_true fit.check,rfl,fit,fit⟩

theorem NumFrame.enterNat {k n : Nat} {C : Br} {H : Frame}
    (h : NumFrame k C H n) (p : Nat) (w : E) (fit : OK k [] w (.obj 0)) (lt : p < C.length)
    (at' : C[p]? = some (pos (.number w))) : NumFrame k C (H.enter .nat w C p) (n+1) := by
  intro j hj
  cases j with
  | zero =>
    have ck := selfOkay fit lt at'
    exact ⟨selfCell w (C.length-p),rfl,ck,ck,rfl,rfl,decide_eq_true fit.check,rfl⟩
  | succ j =>
    obtain ⟨b,row,ck⟩ := h j (by omega)
    exact ⟨b,row,ck.left,ck.right,ck.lhs,ck.rhs,ck.move,ck.ends⟩

theorem NumFrame.enterOther {k n : Nat} {C : Br} {H : Frame}
    (h : NumFrame k C H n) (p : Nat) (w : E) {s : SortTy} (ne : s ≠ .nat) :
    NumFrame k C (H.enter s w C p) n := by
  intro j hj
  obtain ⟨b,row,ck⟩ := h j hj
  have nt : SortTy.nat ≠ s := Ne.symm ne
  exact ⟨b,by simpa [Frame.enter,ne] using row,ck.left,ck.right,
    by simpa [Frame.enter,StockNominalShells.push,nt] using ck.lhs,
    by simpa [Frame.enter,StockNominalShells.push,nt] using ck.rhs,
    ck.move,ck.ends⟩

theorem baseReflected {k : Nat} {C : Br} {p : NumPlan} (b : Base k p C) :
    StockNatPairLicensed.bases k C p = true := by
  apply List.all_eq_true.mpr
  intro i use
  obtain ⟨l,e,port,move,ends,ty,hx⟩ := b i use
  simp [StockNatPairLicensed.basisOK,e,port,move,ends,ty.check,hx.check]

theorem accepts {k : Nat} {p : NatPair}
    (wf : well k p.roof = true) (negative : p.roof[0]? = some (neg (.equality .nat p.l.value p.r.value)))
    (orientation : p.line.ends = (p.l.value,p.r.value))
    (line : p.line.check k p.roof = true) (l : Base k p.l p.roof) (r : Base k p.r p.roof) :
    StockNatPairLicensed.accepts k p = true :=
  decide_eq_true ⟨wf,negative,line,orientation,baseReflected l,baseReflected r⟩

end StockNatCovNumFrame
