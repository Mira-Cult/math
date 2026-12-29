import SourceProofTransport.Source.StockPAOpenUniform

/-! Remaining direct PA recipes. Every roof is an arbitrary signed
bracket with the exact translated conclusion; inherited rows are retained. -/
namespace StockPATotal
open Z3Source RichGentzen RichGentzen.Signed
open StockPAOpenUniform StockLocalNumberCheck StockTesterGoodGuards
open StockPALeavesSymbolicThree (impF rightF stepBody testBody numberFrom numberFromZero numberZero)
open StockPA6NumberTotal

def neRaw : E := .neg (.equality .nat (.succ (.slot 0)) .zero)
def addZRaw : E := .equality .nat (.add (.slot 0) .zero) (.slot 0)
def mulZRaw : E := .equality .nat (.mul (.slot 0) .zero) .zero
def injRaw : E := .arr (.equality .nat (.succ (.slot 1)) (.succ (.slot 0)))
  (.equality .nat (.slot 1) (.slot 0))

theorem numberNominalOK {k i : Nat} (hk : 1 < k) : OK k [] (.number (.p 0 i)) .fm := by
  let B := RichGentzen.plain k
  have w : OT B .nat (.p 0 i) (fun _ => RichGentzen.fresh k .nat i) := by
    simpa [B,RichGentzen.fresh_tag,SortTy.level] using
      (OT.const B (RichGentzen.fresh k .nat i) (show SortTy.nat.level < k from Nat.zero_lt_of_lt hk))
  exact (w.number hk).wf

theorem succNe {k : Nat} {C : Br} (m : neg (quant neRaw) ∈ C) :
    Tree.check k C (StockPALeavesSymbolicThree.succNe C) = true := by
  let x := bindName C
  let a := E.succ x
  let nx := E.number a
  let nz := E.number .zero
  let E0 := E.eq a .zero
  let G := E.conj nz E0
  let Q := E.conj nx G
  let F := opened C neRaw
  let D := pos Q :: F
  let J := pos nx :: pos G :: D
  let W := pos nz :: pos E0 :: J
  have negQ : neg (.neg Q) ∈ F := target (a := neRaw) (C := C)
  have l : (Line.hyp a .zero).check k W = true :=
    decide_eq_true (show pos E0 ∈ W from List.Mem.tail _ (List.Mem.head _))
  have endline : (Tree.impossible x (.hyp a .zero)).check k W = true := by
    exact Bool.and_eq_true_iff.mpr ⟨l,decide_eq_true rfl⟩
  have y : (Tree.andT nz E0 (.impossible x (.hyp a .zero))).check k J = true :=
    andTChecked (List.Mem.tail _ (List.Mem.head _)) endline
  have z : (Tree.andT nx G (.andT nz E0 (.impossible x (.hyp a .zero)))).check k D = true :=
    andTChecked (List.Mem.head _) y
  have res : (Tree.notF Q (.andT nx G (.andT nz E0 (.impossible x (.hyp a .zero))))).check k F = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true negQ,z⟩
  let f : E → Br → Tree := fun x _ =>
    .notF (.equality .nat (.succ x) .zero)
      (.andT (.number (.succ x)) (.conj (.number .zero) (.eq (.succ x) .zero))
        (.andT (.number .zero) (.eq (.succ x) .zero) (.impossible x (.hyp (.succ x) .zero))))
  exact outer (a := neRaw) (f := f) m res

theorem numberZeroChecked {k : Nat} {C : Br} (m : neg (.number .zero) ∈ C) :
    (numberZero C).check k C = true := by
  let w := E.p 1 (bound C)
  let i := E.invariant w
  let j := E.induct w
  let G := E.conj i j
  let z := E.ap w .zero
  let D := neg (.arr G z)::C
  let H := rightF G z D
  let F := pos i::pos j::H
  let V := pos z::pos (stepBody w)::F
  have cl : (Tree.clash w .zero).check k V = true := by
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (show pos z ∈ V from List.Mem.head _),
      decide_eq_true (show neg z ∈ V from
        List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))⟩
  have f : (Tree.andT z (stepBody w) (.clash w .zero)).check k F = true :=
    andTChecked (show pos (.conj z (stepBody w)) ∈ F from List.Mem.tail _ (List.Mem.head _)) cl
  have h : (Tree.andT i j (.andT z (stepBody w) (.clash w .zero))).check k H = true :=
    andTChecked (by simp [H,rightF,G]) f
  have x : (impF G z (.andT i j (.andT z (stepBody w) (.clash w .zero)))).check k D = true :=
    StockCanonicalSpec.impF_check (List.Mem.head _) h
  unfold numberZero
  apply freshChecked m (Nat.le_refl _)
  change (impF G z (.andT i j (.andT z (stepBody w) (.clash w .zero)))).check k
    (neg (E.plug w 0 (testBody .zero)) :: C) = true
  rw [openedTest (show StockGroundTarget.ClosedAt 0 w from trivial) (show StockGroundTarget.ClosedAt 0 .zero from trivial)]
  exact x

theorem addZero {k : Nat} {C : Br} (hk : 1 < k) (m : neg (quant addZRaw) ∈ C) :
    Tree.check k C (StockPALeavesSymbolicThree.addZ C) = true := by
  let D := opened C addZRaw
  let x := bindName C
  let a := E.add x .zero
  let nx := E.number x
  let na := E.number a
  let e := E.eq a x
  let G := E.conj nx e
  let d := Line.addZ x
  have xOK : OK k [] x (.obj 0) := .p (Nat.zero_lt_of_lt hk)
  have aOK : OK k [] a (.obj 0) := .add xOK (.zero (Nat.zero_lt_of_lt hk))
  have ty : OK k [] nx .fm := numberNominalOK hk
  have cx : pos nx ∈ D := input
  have negTop : neg (.conj na G) ∈ D := target (a := addZRaw) (C := C)
  have dl : d.check k (neg na::D) = true := decide_eq_true xOK.check
  have dr : d.check k (neg e::neg G::D) = true := decide_eq_true xOK.check
  have l : (numberFrom (neg na::D) x a (.sym d)).check k (neg na::D) = true :=
    numberFromChecked (List.Mem.tail _ cx) (List.Mem.head _) xOK aOK hk dl rfl
  have mid : (StockCanonicalSpec.identity nx (neg nx::neg G::D)).check k (neg nx::neg G::D) = true :=
    StockCanonicalSpec.identity_check ty (List.Mem.tail _ (List.Mem.tail _ cx)) (List.Mem.head _)
  have close : (Tree.clashE d).check k (neg e::neg G::D) = true :=
    Bool.and_eq_true_iff.mpr ⟨dr,decide_eq_true (show neg e ∈ neg e::neg G::D from List.Mem.head _)⟩
  have res := andFChecked negTop l (andFChecked (List.Mem.head _) mid close)
  let f : E → Br → Tree := fun x D =>
    let a := E.add x .zero
    let nx := E.number x
    let na := E.number a
    let e := E.eq a x
    let d := Line.addZ x
    .andF na (.conj nx e) (numberFrom (neg na :: D) x a (.sym d))
      (.andF nx e (StockCanonicalSpec.identity nx (neg nx :: neg (.conj nx e) :: D)) (.clashE d))
  exact outer (a := addZRaw) (f := f) m res

theorem mulZero {k : Nat} {C : Br} (hk : 1 < k) (m : neg (quant mulZRaw) ∈ C) :
    Tree.check k C (StockPALeavesSymbolicThree.mulZ C) = true := by
  let D := opened C mulZRaw
  let x := bindName C
  let a := E.mul x .zero
  let nz := E.number .zero
  let na := E.number a
  let e := E.eq a .zero
  let G := E.conj nz e
  let d := Line.mulZ x
  have xOK : OK k [] x (.obj 0) := .p (Nat.zero_lt_of_lt hk)
  have aOK : OK k [] a (.obj 0) := .mul xOK (.zero (Nat.zero_lt_of_lt hk))
  have negTop : neg (.conj na G) ∈ D := target (a := mulZRaw) (C := C)
  have dl : d.check k (neg na::D) = true := decide_eq_true xOK.check
  have dr : d.check k (neg e::neg G::D) = true := decide_eq_true xOK.check
  have l : (numberFromZero (neg na::D) a (.sym d)).check k (neg na::D) = true :=
    numberFromZeroChecked (List.Mem.head _) aOK hk dl rfl
  have mid : (numberZero (neg nz::neg G::D)).check k (neg nz::neg G::D) = true :=
    numberZeroChecked (List.Mem.head _)
  have close : (Tree.clashE d).check k (neg e::neg G::D) = true :=
    Bool.and_eq_true_iff.mpr ⟨dr,decide_eq_true (show neg e ∈ neg e::neg G::D from List.Mem.head _)⟩
  let f : E → Br → Tree := fun x D =>
    let a := E.mul x .zero
    let nz := E.number .zero
    let na := E.number a
    let e := E.eq a .zero
    let d := Line.mulZ x
    .andF na (.conj nz e) (numberFromZero (neg na :: D) a (.sym d))
      (.andF nz e (numberZero (neg nz :: neg (.conj nz e) :: D)) (.clashE d))
  exact outer (a := mulZRaw) (f := f) m (andFChecked negTop l (andFChecked (List.Mem.head _) mid close))

theorem succInj {k : Nat} {C : Br} (hk : 1 < k) (m : neg (quant (quant injRaw)) ∈ C) :
    Tree.check k C (StockPALeavesSymbolicSix.succInj C) = true := by
  let D := opened C (quant injRaw)
  let x := bindName C
  let y := bindName D
  let raw := E.plug x 1 injRaw
  let F := opened D raw
  let a := E.succ x
  let b := E.succ y
  let r := E.eq a b
  let h := E.equality .nat a b
  let g := E.equality .nat x y
  let H := rightF h g F
  let G := [pos (.number b),pos r,pos (.number a),pos (.conj (.number b) r)] ++ H
  let sm := E.eq x y
  let nx := E.number x
  let ny := E.number y
  let I := E.conj ny sm
  let d := Line.inj x y (.hyp a b)
  let px := StockCanonicalSpec.identity nx (neg nx :: G)
  let py := StockCanonicalSpec.identity ny (neg ny :: neg I :: G)
  have mainNeg : neg (.arr h g) ∈ F := target (a := raw) (C := D)
  have aX : pos nx ∈ F := inherit (input (a := quant injRaw) (C := C))
  have aY : pos ny ∈ F := input
  have hX : pos nx ∈ G := List.mem_append_right _
    (StockTesterGoodCore.retain (rightFAbove h g F) _ aX)
  have hY : pos ny ∈ G := List.mem_append_right _
    (StockTesterGoodCore.retain (rightFAbove h g F) _ aY)
  have cX : px.check k (neg nx::G) = true :=
    StockCanonicalSpec.identity_check (numberNominalOK hk) (List.Mem.tail _ hX) (List.Mem.head _)
  have cY : py.check k (neg ny::neg I::G) = true :=
    StockCanonicalSpec.identity_check (numberNominalOK hk)
      (List.Mem.tail _ (List.Mem.tail _ hY)) (List.Mem.head _)
  have hr : pos r ∈ G := List.Mem.tail _ (List.Mem.head _)
  have hd : d.check k (neg sm::neg I::G) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true (List.Mem.tail _ (List.Mem.tail _ hr)),decide_eq_true rfl⟩
  have close : (Tree.clashE d).check k (neg sm::neg I::G) = true :=
    Bool.and_eq_true_iff.mpr ⟨hd,decide_eq_true (show neg sm ∈ neg sm::neg I::G from List.Mem.head _)⟩
  have posH : pos h ∈ H := List.Mem.tail _ (List.Mem.head _)
  have negH : neg g ∈ H := List.Mem.head _
  have ng : neg g ∈ G := List.mem_append_right _ negH
  have aT : (Tree.andF nx I px (.andF ny sm py (.clashE d))).check k G = true :=
    andFChecked ng cX (andFChecked (List.Mem.head _) cY close)
  have first : (Tree.andT (.number b) r (.andF nx I px (.andF ny sm py (.clashE d)))).check k
      (pos (.number a)::pos (.conj (.number b) r)::H) = true :=
    andTChecked (List.Mem.tail _ (List.Mem.head _)) aT
  have both : (Tree.andT (.number a) (.conj (.number b) r)
      (.andT (.number b) r (.andF nx I px (.andF ny sm py (.clashE d))))).check k H = true :=
    andTChecked posH first
  let conclude : E → E → Br → Tree := fun x y F =>
    let a := E.succ x
    let b := E.succ y
    let r := E.eq a b
    let h := E.equality .nat a b
    let g := E.equality .nat x y
    let G := [pos (.number b),pos r,pos (.number a),pos (.conj (.number b) r)] ++ rightF h g F
    let sm := E.eq x y
    let nx := E.number x
    let ny := E.number y
    let px := StockCanonicalSpec.identity nx (neg nx :: G)
    let py := StockCanonicalSpec.identity ny (neg ny :: neg (.conj ny sm) :: G)
    let d := Line.inj x y (.hyp a b)
    impF h g (.andT (.number a) (.conj (.number b) r)
      (.andT (.number b) r (.andF nx (.conj ny sm) px (.andF ny sm py (.clashE d)))))
  have node : Tree.check k F (conclude x y F) = true :=
    StockCanonicalSpec.impF_check mainNeg both
  have head : Tree.check k D (StockPALeavesSymbolicThree.natOuter D raw (conclude x)) = true :=
    outer (a := raw) (f := conclude x) (target (a := quant injRaw) (C := C)) node
  exact outer (a := quant injRaw) (f := fun x D =>
    StockPALeavesSymbolicThree.natOuter D (E.plug x 1 injRaw) (conclude x)) m head

def conclusion : PAAxiom → E
  | .succNeZero => quant neRaw
  | .succInj => quant (quant injRaw)
  | .addZero => quant addZRaw
  | .mulZero => quant mulZRaw
  | .addSucc => quant (quant addRaw)
  | .mulSucc => quant (quant mulRaw)

theorem authored (ν : Names) (ax : PAAxiom) : form ν ax.formula = conclusion ax := by
  cases ax <;> rfl

theorem checkKit {k : Nat} {C : Br} {ax : PAAxiom} (hk : 1 < k)
    (main : neg (conclusion ax) ∈ C) :
    Tree.check k C (StockPALeavesSymbolicSix.kit C ax) = true := by
  cases ax
  · exact succNe main
  · exact succInj hk main
  · exact addZero hk main
  · exact addSucc hk main
  · exact mulZero hk main
  · exact mulSucc hk main

end StockPATotal
