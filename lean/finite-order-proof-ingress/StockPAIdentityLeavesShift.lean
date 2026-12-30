import StockPAIdentityShift
import StockPATesterShift

/-! Actual PA leaf normalization to the constant-footprint template.
The restricted outer binder invokes the identity only with closed names. -/
namespace StockPAIdentityLeavesShift
open Z3Source RichGentzen RichGentzen.Signed StockPAOuterShift StockPAZeroShift
open StockPATesterShift (rightTrue leftTrue)
open StockScopeFieldShift (Aligned alignPos alignNeg freshMatch)
open StockPALeavesSymbolicThree
  (impT impF rightF leftT testBody invMatrix stepBody numberFrom moveClose succNe addZ)
open StockGroundTarget (ClosedAt)
local notation "S" => StockScopeFieldShift.shift
local notation "P" => StockScopeFieldShift.plug

theorem closedNat (j : Nat) : ClosedAt 0 (E.number (.p 0 j)) := by
  simp [ClosedAt,E.number,E.invariant,E.induct,E.iff,E.arr,E.up2,E.up]

theorem closedTester (j : Nat) : ClosedAt 0
    (.conj (E.invariant (.p 1 j)) (E.induct (.p 1 j))) := by
  simp [ClosedAt,E.invariant,E.induct,E.iff,E.arr,E.up2,E.up]

theorem fromShift {n : Nat} {C D : Br} (h : Aligned n C D) (a b : E) (d : Line) :
    numberFrom C (S n a) (S n b) (line n d) = tree n (numberFrom D a b d) := by
  let Q := E.p 1 (bound D)
  let i := E.invariant Q
  let j := E.induct Q
  let G := E.conj i j
  let m := E.ap Q b
  let old := E.ap Q a
  have e0 := freshMatch h 1
  have eqR : bound C = n+bound D := h
  have f := alignPos (alignPos (rightFrame (alignNeg h (.arr G m)) G m) j) i
  have g := alignPos f (.arr G old)
  have body := StockPAIdentityShift.identity n G _ _ (leftTrue g G old) (closedTester _)
  have move := simpleMove n Q a b d
  unfold numberFrom
  dsimp only
  rw [e0,eqR]
  simp only [tree,StockScopeFieldShift.shift,invar,induc,tst,impF,impT,simpleMove]
  exact congrArg (fun tail => Tree.fresh 1 (testBody (S n b)) (n+bound D)
    (impF (S n G) (S n m) (.andT (S n i) (S n j)
      (.allT 1 (testBody (S n a)) (S n Q) (impT (S n G) (S n old) tail
        (moveClose (S n Q) (S n a) (S n b) (line n d))))))) body

theorem neZero {n : Nat} {C D : Br} (h : Aligned n C D) :
    succNe C = tree n (succNe D) := by
  unfold succNe
  refine outerNat h (.neg (E.equality .nat (.succ (.slot 0)) .zero)) ?_
  intro x C' D' hx
  simp only [tree,StockScopeFieldShift.shift,eqShift,numberShift,line]

theorem addZero {n : Nat} {C D : Br} (h : Aligned n C D) (wrong : Bool) :
    addZ C wrong = tree n (addZ D wrong) := by
  unfold addZ
  refine actualOuterNat h (E.equality .nat (.add (.slot 0) .zero) (.slot 0)) ?_
  intro C' D' hc
  let x := E.p 0 (bound D)
  let a := E.add x .zero
  let nx := E.number x
  let na := E.number a
  let r := E.eq a x
  let d := Line.addZ x
  have A := fromShift (alignNeg hc na) x a (.sym d)
  have B := StockPAIdentityShift.identity n nx _ _
    (alignNeg (alignNeg hc (.conj nx r)) nx) (closedNat _)
  have L : (if wrong then (line n d).sym else line n d) =
      line n (if wrong then d.sym else d) := by cases wrong <;> rfl
  change Tree.andF (S n na) (S n (.conj nx r))
    (numberFrom (neg (S n na)::C') (S n x) (S n a) (line n d.sym))
    (.andF (S n nx) (S n r) (StockCanonicalSpec.identity (S n nx)
      (neg (S n nx)::neg (S n (.conj nx r))::C'))
      (.clashE (if wrong then (line n d).sym else line n d))) = _
  rw [A,B,L]
  rfl

#print axioms fromShift
#print axioms neZero
#print axioms addZero
end StockPAIdentityLeavesShift
