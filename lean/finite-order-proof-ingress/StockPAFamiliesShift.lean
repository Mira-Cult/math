import StockPAIdentityLeavesShift

/-! Generic finite two-Nat binder transport, independent of actual
signed Number proof generation. -/
namespace StockPAFamiliesShift
open Z3Source RichGentzen RichGentzen.Signed StockPAOuterShift StockPAZeroShift
open StockPAIdentityLeavesShift
open StockScopeFieldShift (Aligned alignPos alignNeg freshMatch)
open StockPALeavesSymbolicThree (impF impT rightF leftT testBody invMatrix stepBody natOuter)
open StockPALeavesSymbolicSix
local notation "S" => StockScopeFieldShift.shift
local notation "shiftPlug" => StockScopeFieldShift.plug

def twice (C : Br) (raw : E) (body : E → E → Br → Tree) : Tree :=
  natOuter C (.all 0 (E.arr (E.number (.slot 0)) raw))
    (fun x D => natOuter D (E.plug x 1 raw) (body x))

theorem twiceEq {n : Nat} {C D : Br} (h : Aligned n C D) (raw : E)
    (constant : S n raw = raw) {f g : E → E → Br → Tree}
    (body : ∀ i j {P Q}, Aligned n P Q →
      f (.p 0 (n+i)) (.p 0 (n+j)) P = tree n (g (.p 0 i) (.p 0 j) Q)) :
    twice C raw f = tree n (twice D raw g) := by
  unfold twice
  have frame : S n (.all 0 (E.arr (E.number (.slot 0)) raw)) =
      .all 0 (E.arr (E.number (.slot 0)) raw) := by
    simp only [StockScopeFieldShift.shift,E.arr,numberShift,constant]
  have between : ∀ {P Q : Br}, Aligned n P Q →
      natOuter P (E.plug (.p 0 (n+bound D)) 1 raw) (f (.p 0 (n+bound D))) =
        tree n (natOuter Q (E.plug (.p 0 (bound D)) 1 raw) (g (.p 0 (bound D)))) := by
    intro P Q here
    let x := E.p 0 (bound D)
    have localRaw : S n (E.plug x 1 raw) = E.plug (.p 0 (n+bound D)) 1 raw := by
      rw [shiftPlug,constant]
      rfl
    have inner := actualOuterNat here (E.plug x 1 raw)
      (f := f (.p 0 (n+bound D))) (g := g x) (body (bound D) (bound Q))
    rw [localRaw] at inner
    exact inner
  have eq := actualOuterNat h (.all 0 (E.arr (E.number (.slot 0)) raw))
    (f := fun x P => natOuter P (E.plug x 1 raw) (f x))
    (g := fun x Q => natOuter Q (E.plug x 1 raw) (g x)) between
  rw [frame] at eq
  exact eq

theorem injection {n : Nat} {C D : Br} (h : Aligned n C D) (wrong : Bool) :
    succInj C wrong = tree n (succInj D wrong) := by
  unfold succInj
  let raw := E.arr (E.equality .nat (.succ (.slot 1)) (.succ (.slot 0)))
    (E.equality .nat (.slot 1) (.slot 0))
  refine twiceEq h raw rfl ?_
  intro i j P Q h'
  let x := E.p 0 i
  let y := E.p 0 j
  let a := E.succ x
  let b := E.succ y
  let e := E.eq a b
  let H := E.equality .nat a b
  let G := E.equality .nat x y
  let nx := E.number x
  let ny := E.number y
  let sm := E.eq x y
  let d := Line.inj x y (.hyp a b)
  have scope := alignPos (alignPos (alignPos (alignPos (rightFrame h' H G) (.conj (.number b) e))
    (.number a)) e) (.number b)
  have L := StockPAIdentityShift.identity n nx _ _ (alignNeg scope nx) (closedNat i)
  have R := StockPAIdentityShift.identity n ny _ _ (alignNeg (alignNeg scope (.conj ny sm)) ny)
    (closedNat j)
  have J : (if wrong then (line n d).sym else line n d) =
      line n (if wrong then d.sym else d) := by cases wrong <;> rfl
  let F := pos (S n (.number b))::pos (S n e)::pos (S n (.number a))::
    pos (S n (.conj (.number b) e))::rightF (S n H) (S n G) P
  change impF (S n H) (S n G)
    (.andT (S n (.number a)) (S n (.conj (.number b) e))
      (.andT (S n (.number b)) (S n e)
        (.andF (S n nx) (S n (.conj ny sm)) (StockCanonicalSpec.identity (S n nx) (neg (S n nx)::F))
          (.andF (S n ny) (S n sm) (StockCanonicalSpec.identity (S n ny)
            (neg (S n ny)::neg (S n (.conj ny sm))::F)) (.clashE (if wrong then (line n d).sym else line n d)))))) = _
  dsimp only [F]
  rw [L,R,J]
  rfl

def NumberMoves (n : Nat) : Prop :=
  ∀ v {C D}, Aligned n C D → number C (S n v) = tree n (number D v)

theorem equality {n : Nat} (H : NumberMoves n) {C D : Br} (h : Aligned n C D)
    (a b : E) (d : Line) (wrong : Bool) :
    eqProof C (S n a) (S n b) (line n d) wrong = tree n (eqProof D a b d wrong) := by
  let A := E.number a
  let B := E.number b
  let e := E.eq a b
  have L := H a (alignNeg h A)
  have R := H b (alignNeg (alignNeg h (.conj B e)) B)
  have J : (if wrong then (line n d).sym else line n d) =
      line n (if wrong then d.sym else d) := by cases wrong <;> rfl
  unfold eqProof
  dsimp only
  simp only [← numberShift]
  change Tree.andF (S n A) (S n (.conj B e)) (number (neg (S n A) :: C) (S n a))
    (.andF (S n B) (S n e) (number (neg (S n B) :: neg (S n (.conj B e)) :: C) (S n b))
      (.clashE (if wrong then (line n d).sym else line n d))) = _
  rw [L,R,J]
  rfl

theorem arithmetic {n : Nat} (H : NumberMoves n) {C D : Br} (h : Aligned n C D)
    (mul wrong : Bool) : arithmeticSucc mul C wrong = tree n (arithmeticSucc mul D wrong) := by
  unfold arithmeticSucc
  cases mul
  · let raw := E.equality .nat (.add (.slot 1) (.succ (.slot 0))) (.succ (.add (.slot 1) (.slot 0)))
    refine twiceEq h raw rfl ?_
    intro i j P Q nats
    exact equality H nats (.add (.p 0 i) (.succ (.p 0 j))) (.succ (.add (.p 0 i) (.p 0 j)))
      (.addS (.p 0 i) (.p 0 j)) wrong
  · let raw := E.equality .nat (.mul (.slot 1) (.succ (.slot 0))) (.add (.mul (.slot 1) (.slot 0)) (.slot 1))
    refine twiceEq h raw rfl ?_
    intro i j P Q nats
    exact equality H nats (.mul (.p 0 i) (.succ (.p 0 j))) (.add (.mul (.p 0 i) (.p 0 j)) (.p 0 i))
      (.mulS (.p 0 i) (.p 0 j)) wrong

#print axioms twiceEq
#print axioms injection
#print axioms arithmetic

end StockPAFamiliesShift
