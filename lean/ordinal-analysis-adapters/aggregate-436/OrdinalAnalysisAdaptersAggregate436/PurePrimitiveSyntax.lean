import NativeSelectedSemantics
import OrderTraversal
import OrdinalAnalysisAdaptersAggregate436.PureFormationTree
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 10000
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeSelectedSemantics NativeQuery.NativeChurchBuilders
open OrderGradedTyping OrderPotential OrderFormation Aperture.Bridge

theorem _root_.NativeLongAsk.OrderGradedTyping.GTyped.weakTerm {g : Nat} {Δ : List Kind} {Γ : List Ty} {a : Ty} {t : Term}
    (h : GTyped g Δ Γ t a) (b : Ty) : GTyped g Δ (b::Γ) (t.ren (·+1)) a :=
  h.ren (·+1) (fun _ _ e=>e)

theorem _root_.NativeLongAsk.OrderGradedTyping.GTyped.weakType {g : Nat} {Δ : List Kind} {Γ : List Ty} {a : Ty} {t : Term}
    (h : GTyped g Δ Γ t a) (k : Kind) :
    GTyped g (k::Δ) (Γ.map (fun a=>a.ren (·+1))) (t.tyRen (·+1)) (a.ren (·+1)) :=
  h.tyRen (·+1) (fun _ _ e=>e)

theorem rawSuccG {g : Nat} {Δ : List Kind} {Γ : List Ty} {t : Term}
    (h : GTyped g Δ Γ t CN) : GTyped g Δ Γ (rawSucc t) CN := by
  let A := Ty.var 0
  have hA : Graded g (.star::Δ) A .star:=.var rfl (allowedStar g)
  have ht := ((h.weakType .star).weakTerm (.arr A A)).weakTerm A
  rw [show CN.ren (·+1)=CN from Ty.renClosed Ty.cnClosed (fun _ hi=>False.elim (Nat.not_lt_zero _ hi))] at ht
  exact .gen (allowedStar g) (.lam (.arr hA hA) (.lam hA (.app (.var rfl (.arr hA hA))
    (.app (.app (.spec ht hA) (.var rfl (.arr hA hA))) (.var rfl hA)))))

theorem pairG {g : Nat} {Δ : List Kind} {a b : Ty}
    (ha : Graded g Δ a .star) (hb : Graded g Δ b .star) :
    Graded g Δ (PairType a b) .star := by
  exact .all (allowedStar g) (.arr (.arr (ha.weak .star) (.arr (hb.weak .star)
    (.var rfl (allowedStar g)))) (.var rfl (allowedStar g)))

theorem rawPairG {g : Nat} {Δ : List Kind} {Γ : List Ty} {x y : Term} {a b : Ty}
    (ha : Graded g Δ a .star) (hb : Graded g Δ b .star)
    (hx : GTyped g Δ Γ x a) (hy : GTyped g Δ Γ y b) :
    GTyped g Δ Γ (rawPair a b x y) (PairType a b) := by
  have hA : Graded g (.star::Δ) (.var 0) .star:=.var rfl (allowedStar g)
  have ht := Graded.arr (ha.weak .star) (.arr (hb.weak .star) hA)
  exact .gen (allowedStar g) (.lam ht (.app (.app (.var rfl ht) ((hx.weakType .star).weakTerm _))
    ((hy.weakType .star).weakTerm _)))

theorem rawFstG {g : Nat} {Δ : List Kind} {Γ : List Ty} {p : Term} {a b : Ty}
    (ha : Graded g Δ a .star) (hb : Graded g Δ b .star)
    (hp : GTyped g Δ Γ p (PairType a b)) :
    GTyped g Δ Γ (pairFstTerm a b p) a := by
  have h := GTyped.spec hp ha
  rw [pairPlug] at h
  exact .app h (.lam ha (.lam hb (.var rfl ha)))

theorem rawSndG {g : Nat} {Δ : List Kind} {Γ : List Ty} {p : Term} {a b : Ty}
    (ha : Graded g Δ a .star) (hb : Graded g Δ b .star)
    (hp : GTyped g Δ Γ p (PairType a b)) :
    GTyped g Δ Γ (pairSndTerm a b p) b := by
  have h := GTyped.spec hp hb
  rw [pairPlug] at h
  exact .app h (.lam ha (.lam hb (.var rfl hb)))

theorem rawPRG {g : Nat} {Δ : List Kind} {Γ : List Ty} {n : Nat}
    (p : PR n) (xs : Fin n→Term) (h : ∀ i,GTyped g Δ Γ (xs i) CN) :
    GTyped g Δ Γ (rawPR p xs) CN := by
  induction p generalizing Γ with
  | zero => exact OrderTraversal.numeralG _ _ _ _
  | succ => exact rawSuccG (h 0)
  | proj i => exact h i
  | comp f gs ih ihg => exact ih _ (fun i=>ihg i _ h)
  | recN b f ihb ihf =>
    let P := PairType CN CN
    have hc:=cnGraded g Δ
    have hp:=pairG hc hc
    have pv : GTyped g Δ (P::Γ) (.var 0) P:=.var rfl hp
    have ix:=rawFstG hc hc pv
    have acc:=rawSndG hc hc pv
    have step := ihf (Fin.cases _ (Fin.cases _ (fun i=>(xs i.succ).ren (·+1)))) (by
      intro i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_ ) j) i
      · exact acc
      · exact ix
      · exact (h k.succ).weakTerm P)
    exact rawSndG hc hc (.app (.app (.spec (h 0) hp) (.lam hp (rawPairG hc hc (rawSuccG ix) step)))
      (rawPairG hc hc (OrderTraversal.numeralG _ _ _ _) (ihb _ (fun i=>h i.succ))))

theorem _root_.NativeLongAsk.OrderFormation.Pure.ren {t : Term} (h : Pure t) (r : Nat→Nat) : Pure (t.ren r) := by
  induction h generalizing r with
  | var=>exact .var _
  | lam _ ih=>exact .lam (ih _)
  | app _ _ ih jh=>exact .app (ih _) (jh _)
  | gen _ ih=>exact .gen (ih _)
  | spec _ ih=>exact .spec (ih _)
theorem _root_.NativeLongAsk.OrderFormation.Pure.tyRen {t : Term} (h : Pure t) (r : Nat→Nat) : Pure (t.tyRen r) := by
  induction h generalizing r with
  | var=>exact .var _
  | lam _ ih=>exact .lam (ih _)
  | app _ _ ih jh=>exact .app (ih _) (jh _)
  | gen _ ih=>exact .gen (ih _)
  | spec _ ih=>exact .spec (ih _)
theorem numeralIsPure (n : Nat) : Pure (NativeLongAsk.numeral n) := by
  apply Pure.gen
  apply Pure.lam
  apply Pure.lam
  induction n with
  | zero=>exact .var _
  | succ n ih=>exact .app (.var _) ih

theorem rawSuccPure {t : Term} (h : Pure t) : Pure (rawSucc t) :=
  .gen (.lam (.lam (.app (.var _) (.app (.app (.spec (((h.tyRen _).ren _).ren _)) (.var _)) (.var _)))))
theorem rawPairPure (a b : Ty) {x y : Term} (hx : Pure x) (hy : Pure y) : Pure (rawPair a b x y) :=
  .gen (.lam (.app (.app (.var _) ((hx.tyRen _).ren _)) ((hy.tyRen _).ren _)))
theorem rawFstPure (a b : Ty) {p : Term} (h : Pure p) : Pure (pairFstTerm a b p) :=
  .app (.spec h) (.lam (.lam (.var _)))
theorem rawSndPure (a b : Ty) {p : Term} (h : Pure p) : Pure (pairSndTerm a b p) :=
  .app (.spec h) (.lam (.lam (.var _)))
theorem rawPRPure {n : Nat} (p : PR n) (xs : Fin n→Term) (h : ∀ i,Pure (xs i)) : Pure (rawPR p xs) := by
  induction p with
  | zero=>exact numeralIsPure _
  | succ=>exact rawSuccPure (h 0)
  | proj i=>exact h i
  | comp f gs ih ihg=>exact ih _ (fun i=>ihg i _ h)
  | recN b f ihb ihf=>
    let P:=PairType CN CN
    have ix:=rawFstPure CN CN (.var 0)
    have acc:=rawSndPure CN CN (.var 0)
    have step := ihf (Fin.cases _ (Fin.cases _ (fun i=>(xs i.succ).ren (·+1)))) (by
      intro i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_ ) j) i
      · exact acc
      · exact ix
      · exact (h k.succ).ren _)
    exact rawSndPure CN CN (.app (.app (.spec (h 0)) (.lam (rawPairPure CN CN (rawSuccPure ix) step)))
      (rawPairPure CN CN (numeralIsPure _) (ihb _ (fun i=>h i.succ))))

def orderIfZero (I : Ty) (x y z : Term) : Term :=
  let A:=Ty.arr CN I
  .app (.app (.app (.spec x A) (.lam A ((rawThunk z).ren (·+1)))) (rawThunk y))
    (NativeLongAsk.numeral 0)

theorem orderIfG {g : Nat} {Δ : List Kind} {Γ : List Ty} {I : Ty} {x y z : Term}
    (hI : Graded g Δ I .star) (hx : GTyped g Δ Γ x CN) (hy : GTyped g Δ Γ y I) (hz : GTyped g Δ Γ z I) :
    GTyped g Δ Γ (orderIfZero I x y z) I := by
  have hc:=cnGraded g Δ
  have hA:=Graded.arr hc hI
  have hy' : GTyped g Δ Γ (rawThunk y) (.arr CN I):=.lam hc (hy.weakTerm CN)
  have hz' : GTyped g Δ Γ (rawThunk z) (.arr CN I):=.lam hc (hz.weakTerm CN)
  exact .app (.app (.app (.spec hx hA) (.lam hA (hz'.weakTerm _))) hy') (OrderTraversal.numeralG _ _ _ _)

theorem orderIfPure (I : Ty) {x y z : Term} (hx : Pure x) (hy : Pure y) (hz : Pure z) :
    Pure (orderIfZero I x y z) :=
  .app (.app (.app (.spec hx) (.lam ((Pure.lam (hz.ren _)).ren _))) (.lam (hy.ren _))) (numeralIsPure _)

#print axioms rawPRG
#print axioms rawPRPure
#print axioms orderIfG
end NativeLongAsk.OrderSemantic
