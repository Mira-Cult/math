import PrimitiveDescent.Internal.PRDescentRaw

/-! The two operations that must inspect private syntax, as actual
    unary primitive-recursive expressions over a shared register. -/
namespace Aperture.Graded.PrimitiveDescent.Encoded
open Aperture.Bridge
open Aperture.Batch hiding bit
open Aperture.KB hiding legal legalExact
open Aperture.Code (bit E unary one two left right pair hd tl inc pred constant consCode
  chooseZero eqIf neg sub add revStep revMap mapCode iterate loop
  ltIf runOne runPair runTwo runChoose runInc runLt runConstant runIterate constEq
  varEq pairEq leftEq rightEq consEq tlEq hdEq incEq zeroEq ifEq predEq ltEq negEq addEq)
open Aperture.Graded.Code (V frame make makeGuard link box pool readPool
  ret push args block gapCode stack state retEq pushEq makeEq applyTwo
  guardExact gapExact hitExact readExact negBit)

def pickIndex (a l : E) := ltIf a (one pred (left l)) a (one pred (left l))

theorem indexSpec {a l : E} {s i vs} (ha : unary a s = i) (hl : unary l s = pool vs) :
    unary (pickIndex a l) s = min i (vs.length-1) := by
  simp only [pickIndex,ltEq,predEq,leftEq,hl,ha,pool,decoded]
  split <;> omega

def build (d x k p l : E) :=
  let t := left (right p)
  let a := right (right p)
  chooseZero t (readPool l (pickIndex a l) k)
    (eqIf t (constant 1) (ret (Wide.protect d (make 4 (pair a l))) k)
     (eqIf t (constant 2) (ret x (Code.push 1 (pair (left a) l) (Code.push 2 (pair (right a) l) k)))
      (eqIf t (constant 3)
        (ret x (Code.push 1 (pair (left a) l) (Code.push 5 (constant 0)
          (Code.push 7 (pair (right a) (pair (constant 0) (constant 0))) k))))
        (ret x (Code.push 1 (pair a l) (Code.push 5 (constant 0)
          (Code.push 6 (pair d (pair (constant (link (gap 1))) (constant 1))) k)))))))

theorem buildSpec (root : Nat) {d x k p l : E} {s width v ks n vs}
    (hd : unary d s = width) (hx : unary x s = box v)
    (hk : unary k s = stack ks) (hp : unary p s = n) (hl : unary l s = pool vs) :
    unary (build d x k p l) s =
      state (step (privateRules width root) v ks 0 (.build n vs)) + 1 := by
  have a : unary (right (right p)) s = arg n := by rw [rightEq,rightEq,hp]; rfl
  have t : unary (left (right p)) s = tag n := by rw [leftEq,rightEq,hp]; rfl
  rw [step]
  simp only [build,privateRules,pickBody,zeroEq,ifEq,readExact hl hk,indexSpec a hl,
    t,a,Wide.protectSpec,hx,hk,hl,hd,clock_code]
  generalize tag n = j
  match j with
  | 0 | 1 | 2 | 3 | _+4 =>
    simp (config := { decide := true }) only [clock_code] <;> try rfl
    all_goals rw [state,wrap,box,box]; rfl

def wire (d x k w z r : E) :=
  let t := left (right w)
  let a := right (right w)
  let data := pair z (pair r x)
  chooseZero t (ret (makeGuard d (gapCode z) (neg r) x) k)
    (eqIf t (constant 1) (Wide.hitCode d a x k z r)
      (eqIf t (constant 2)
        (ret (Wide.protect d (make 5 (pair (left a) (pair (right a) data)))) k)
        (ret (Wide.protect d (make 6 (pair a data))) k)))

theorem wireSpec (root : Nat) {d x k w z r : E} {s width v ks h i b}
    (hd : unary d s = width) (hx : unary x s = box v) (hk : unary k s = stack ks)
    (hw : unary w s = h) (hz : unary z s = i) (hr : unary r s = bit b) :
    unary (wire d x k w z r) s =
      state (step (privateRules width root) v ks 0 (.wire h i b)) + 1 := by
  have rev : unary (neg r) s = bit (!b) := by rw [negEq,hr,negBit]
  have blank := guardExact (gapExact z s) rev hx d
  have a : unary (right (right w)) s = arg h := by rw [rightEq,rightEq,hw]; rfl
  have t : unary (left (right w)) s = tag h := by rw [leftEq,rightEq,hw]; rfl
  rw [step]
  simp only [wire,privateRules,pickWire,zeroEq,ifEq,blank,
    Wide.hitCodeSpec,Wide.protectSpec,hd,hitExact width _ hx hk hr,t,a,hx,hk,hz,hr,clock_code]
  generalize tag h = j
  have h1 (m : Nat) : m+3 ≠ 1 := by omega
  have h2 (m : Nat) : m+3 ≠ 2 := by omega
  match j with
  | 0 | 1 | 2 | _+3 =>
    simp (config := { decide := true }) only [h1,h2,ite_true,ite_false,Nat.succ_ne_zero,state,wrap,box]
      <;> try rfl

#print axioms buildSpec
#print axioms wireSpec
end Aperture.Graded.PrimitiveDescent.Encoded
