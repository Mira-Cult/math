import L2Logic.ArithmeticPolynomial
import L2Logic.ArithmeticRemainderUnique

/-! Actual arithmetic source injectivity of the square pair used in
the original Stock least-closed-set recursion graph. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def squarePair (x y:Term) : Term :=
  .add (.mul (.add x y) (.add x y)) x

private def pairRest (x y d i:Term) : Term :=
  let s:=Term.add x y
  .add (.add (.add (.add (.add (.mul (.num 2) (.mul s d)) s) y)
    (.mul d d)) (.mul (.num 2) d)) i

private theorem pairExpand (x y d i:Term) :
    D T Γ (.eq (.add (.mul (.add (.add x y) (.succ d)) (.add (.add x y) (.succ d))) i)
      (.add (squarePair x y) (.succ (pairRest x y d i)))) := by
  let a:=Term.var 0
  let b:=Term.var 1
  let c:=Term.var 2
  let e:=Term.var 3
  let atom:=fun n=>if n=0 then x else if n=1 then y else if n=2 then d else i
  have h:=Polynomial.ring (T:=T) (Γ:=Γ)
    (.add (.mul (.add (.add a b) (.succ c)) (.add (.add a b) (.succ c))) e)
    (.add (squarePair a b) (.succ (pairRest a b c e))) atom (by decide)
  simpa [Polynomial.instantiate,squarePair,pairRest,a,b,c,e,atom,Term.num] using h

theorem squarePairLessImpossible {x y i j:Term} {goal:L2.Form}
    (eq : D T Γ (.eq (squarePair x y) (squarePair i j)))
    (lt : D T Γ (.lt (.add x y) (.add i j))) : D T Γ goal := by
  apply withDifference lt
  intro d
  let Δ:=Γ++[.eq (.add i j) (.add (.add x y) (.succ (.var d)))]
  let H:=under T Δ
  have e:D T Δ (.eq (.add i j) (.add (.add x y) (.succ (.var d)))):=hyp (by simp [Δ])
  have eq':D T Δ (.eq (squarePair x y) (squarePair i j)):=weaken eq (fun f hf=>List.mem_append_left _ hf)
  have a:D T Δ (.eq (squarePair x y) (.add (squarePair x y) (.succ (pairRest x y (.var d) i)))) :=
    eqTrans eq' (eqTrans (congrAddLeft i (congrMul e e)) (pairExpand x y (.var d) i))
  have cancel : D T Δ (.eq .zero (.succ (pairRest x y (.var d) i))) :=
    addCancelLeft (eqTrans (lift (.ax (.pa3 (squarePair x y)))) a)
  exact H.mp (H.mp (H.ex_falso _ _) (lift (.ax (.pa1 (pairRest x y (.var d) i))))) (eqSymm cancel)

theorem squarePairInjective {x y i j:Term}
    (eq : D T Γ (.eq (squarePair x y) (squarePair i j))) :
    D T Γ (.and (.eq x i) (.eq y j)) := by
  let H:=under T Γ
  let E:=L2.Form.eq (.add x y) (.add i j)
  let L:=L2.Form.lt (.add x y) (.add i j)
  let R:=L2.Form.lt (.add i j) (.add x y)
  let goal:=L2.Form.and (.eq x i) (.eq y j)
  have equal:D T Γ (.imp E goal):=by
    apply introImp
    let Δ:=Γ++[E]
    let K:=under T Δ
    have e:D T Δ E:=hyp (by simp [Δ])
    have eq':D T Δ (.eq (squarePair x y) (squarePair i j)):=weaken eq (fun f hf=>List.mem_append_left _ hf)
    have a:D T Δ (.eq x i):=
      addCancelLeft (eqTrans eq' (congrAddLeft i (congrMul (eqSymm e) (eqSymm e))))
    have b:D T Δ (.eq y j):=addCancelLeft (eqTrans e (congrAddLeft j (eqSymm a)))
    exact K.and_intro a b
  have left:D T Γ (.imp L goal):=by
    apply introImp
    exact squarePairLessImpossible (weaken eq (fun f hf=>List.mem_append_left _ hf)) (hyp (by simp [L]))
  have right:D T Γ (.imp R goal):=by
    apply introImp
    exact squarePairLessImpossible (eqSymm (weaken eq (fun f hf=>List.mem_append_left _ hf))) (hyp (by simp [R]))
  exact H.mp (H.or_elim equal (H.or_elim left right)) (lift (compareTotal _ _))

#print axioms squarePairInjective
end L2Logic.ACA0.Context
