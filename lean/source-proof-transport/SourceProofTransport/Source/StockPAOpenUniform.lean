import SourceProofTransport.Source.StockPA6NumberTotal

/-! Symbolic PA binder openings and arithmetic equation output.
Every statement applies under arbitrary inherited ordered signed roof. -/
namespace StockPAOpenUniform
open Z3Source RichGentzen RichGentzen.Signed
open StockLocalNumberCheck StockTesterGoodGuards StockPA6NumberTotal
open StockPALeavesSymbolicThree (impF rightF natOuter)

def quant (raw : E) : E := .all 0 (.arr (.number (.slot 0)) raw)
def bindName (C : Br) : E := .p 0 (bound C)
def opened (C : Br) (raw : E) : Br :=
  let x := bindName C
  let g := E.number x
  let a := E.plug x 0 raw
  rightF g a (neg (.arr g a) :: C)

theorem outer {k : Nat} {C : Br} {a : E} {f : E → Br → Tree}
    (position : neg (quant a) ∈ C)
    (inner : (f (bindName C) (opened C a)).check k (opened C a) = true) :
    (natOuter C a f).check k C = true := by
  let x := bindName C
  let g := E.number x
  let b := E.plug x 0 a
  let D := neg (.arr g b)::C
  have h : E.plug x 0 (E.arr (.number (.slot 0)) a) = E.arr g b := rfl
  unfold natOuter
  apply freshChecked position (Nat.le_refl _)
  change (impF g b (f x (opened C a))).check k
    (neg (E.plug x 0 (E.arr (.number (.slot 0)) a)) :: C) = true
  rw [h]
  exact StockCanonicalSpec.impF_check (show neg (.arr g b) ∈ D from List.Mem.head _) inner

theorem retainOpen {a : E} {C : Br} : StockTesterGoodCore.Above C (opened C a) :=
  StockTesterGoodCore.chain (StockTesterGoodCore.more C [neg (.arr (.number (bindName C)) (E.plug (bindName C) 0 a))])
    (rightFAbove _ _ _)

theorem input {a : E} {C : Br} : pos (.number (bindName C)) ∈ opened C a :=
  List.Mem.tail _ (List.Mem.head _)

theorem target {a : E} {C : Br} : neg (E.plug (bindName C) 0 a) ∈ opened C a :=
  List.Mem.head _

theorem inherit {a : E} {C : Br} {m : Signed} (atOld : m ∈ C) : m ∈ opened C a :=
  StockTesterGoodCore.retain retainOpen _ atOld

theorem andFOut {k : Nat} {C : Br} {a b : E} {p q : Tree}
    (h : neg (.conj a b) ∈ C)
    (l : p.check k (neg a::C) = true) (r : q.check k (neg b::C) = true) :
    (Tree.andF a b p q).check k C = true :=
  andFChecked h l r

/-- The actual PA6 eqProof recipe. Both Number challenges generated
symbolically from their scoped Nat guards, no reflected witness value. -/
theorem eqProof {k : Nat} {C : Br} {a b : E} {d : Line}
    (hk : 1 < k) (h : neg (.equality .nat a b) ∈ C)
    (left : Symbolic C a) (right : Symbolic C b)
    (lineCheck : d.check k C = true) (ends : d.ends = (a,b)) :
    (StockPALeavesSymbolicSix.eqProof C a b d false).check k C = true := by
  let na := E.number a
  let nb := E.number b
  let e := E.eq a b
  let G := E.conj nb e
  have weak (x : E) (S : Br) (hx : Symbolic C x) : Symbolic (S ++ C) x := by
    induction hx with
    | var i haveIt => exact .var i (List.mem_append_right S haveIt)
    | zero => exact .zero
    | succ _ ih => exact .succ ih
    | add _ _ l r => exact .add l r
    | mul _ _ l r => exact .mul l r
  have l : (StockPALeavesSymbolicSix.number (neg na :: C) a).check k (neg na :: C) = true :=
    numberChecked hk (weak a [neg na] left) (List.Mem.head _)
  have r : (StockPALeavesSymbolicSix.number (neg nb :: neg G :: C) b).check k (neg nb :: neg G :: C) = true :=
    numberChecked hk (weak b [neg nb,neg G] right) (List.Mem.head _)
  have check : d.check k (neg e :: neg G :: C) = true :=
    lineMono d (fun x hx => List.Mem.tail _ (List.Mem.tail _ hx)) lineCheck
  have close : (Tree.clashE d).check k (neg e :: neg G :: C) = true := by
    simp only [Tree.check,check,Bool.true_and,ends]
    exact decide_eq_true (show neg e ∈ neg e :: neg G :: C from List.Mem.head _)
  exact andFOut h l (andFOut (List.Mem.head _) r close)

def addRaw : E := .equality .nat (.add (.slot 1) (.succ (.slot 0))) (.succ (.add (.slot 1) (.slot 0)))
def mulRaw : E := .equality .nat (.mul (.slot 1) (.succ (.slot 0))) (.add (.mul (.slot 1) (.slot 0)) (.slot 1))

theorem addSucc {k : Nat} {C : Br} (hk : 1 < k) (atRoot : neg (quant (quant addRaw)) ∈ C) :
    Tree.check k C (StockPALeavesSymbolicSix.arithmeticSucc false C) = true := by
  let D := opened C (quant addRaw)
  let x := bindName C
  let y := bindName D
  let a := E.add x (.succ y)
  let b := E.succ (.add x y)
  let raw := E.plug x 1 addRaw
  let F := opened D raw
  have hD : neg (quant raw) ∈ D := target (a := quant addRaw) (C := C)
  have hF : neg (.equality .nat a b) ∈ F := target (a := raw) (C := D)
  have X : Symbolic F x := .var _ (inherit (input (a := quant addRaw) (C := C)))
  have Y : Symbolic F y := .var _ input
  have typedX : OK k [] x (.obj 0) := .p (Nat.zero_lt_of_lt hk)
  have typedY : OK k [] y (.obj 0) := .p (Nat.zero_lt_of_lt hk)
  have line : (Line.addS x y).check k F = true := by
    simp [Line.check,typedX.check,typedY.check]
  let make : E → Br → Tree := fun y T =>
    StockPALeavesSymbolicSix.eqProof T (E.add x (.succ y)) (E.succ (.add x y)) (Line.addS x y) false
  have inside : Tree.check k F (make y F) = true :=
    eqProof hk hF (.add X (.succ Y)) (.succ (.add X Y)) line rfl
  have middle : Tree.check k D (natOuter D raw make) = true :=
    outer (C := D) (a := raw) (f := make) hD inside
  let f : E → Br → Tree := fun x D => natOuter D (E.plug x 1 addRaw)
    (fun y T => StockPALeavesSymbolicSix.eqProof T (E.add x (.succ y)) (E.succ (.add x y)) (Line.addS x y) false)
  have outside : Tree.check k C (natOuter C (quant addRaw) f) = true :=
    outer (C := C) (a := quant addRaw) (f := f) atRoot middle
  exact outside

theorem mulSucc {k : Nat} {C : Br} (hk : 1 < k) (atRoot : neg (quant (quant mulRaw)) ∈ C) :
    Tree.check k C (StockPALeavesSymbolicSix.arithmeticSucc true C) = true := by
  let D := opened C (quant mulRaw)
  let x := bindName C
  let y := bindName D
  let a := E.mul x (.succ y)
  let b := E.add (.mul x y) x
  let raw := E.plug x 1 mulRaw
  let F := opened D raw
  have hD : neg (quant raw) ∈ D := target (a := quant mulRaw) (C := C)
  have hF : neg (.equality .nat a b) ∈ F := target (a := raw) (C := D)
  have X : Symbolic F x := .var _ (inherit (input (a := quant mulRaw) (C := C)))
  have Y : Symbolic F y := .var _ input
  have typedX : OK k [] x (.obj 0) := .p (Nat.zero_lt_of_lt hk)
  have typedY : OK k [] y (.obj 0) := .p (Nat.zero_lt_of_lt hk)
  have line : (Line.mulS x y).check k F = true := by
    simp [Line.check,typedX.check,typedY.check]
  let make : E → Br → Tree := fun y T =>
    StockPALeavesSymbolicSix.eqProof T (E.mul x (.succ y)) (E.add (.mul x y) x) (Line.mulS x y) false
  have inside : Tree.check k F (make y F) = true :=
    eqProof hk hF (.mul X (.succ Y)) (.add (.mul X Y) X) line rfl
  have middle : Tree.check k D (natOuter D raw make) = true :=
    outer (C := D) (a := raw) (f := make) hD inside
  let f : E → Br → Tree := fun x D => natOuter D (E.plug x 1 mulRaw)
    (fun y T => StockPALeavesSymbolicSix.eqProof T (E.mul x (.succ y)) (E.add (.mul x y) x) (Line.mulS x y) false)
  have outside : Tree.check k C (natOuter C (quant mulRaw) f) = true :=
    outer (C := C) (a := quant mulRaw) (f := f) atRoot middle
  exact outside

end StockPAOpenUniform
