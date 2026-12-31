import OrderCPSTypes
import OrderPotentialSubstitution
set_option autoImplicit false
namespace NativeLongAsk.OrderCPS
open NativeLongAsk OrderPotential OrderFormation

def kont (R A : Ty) : Ty := .arr A R

def returnValue (R A : Ty) (v : Term) : Term :=
  .lam (kont R A) (.app (.var 0) (v.ren (·+1)))

theorem returnTyped {Δ : List Kind} {Γ : List Ty} {R A : Ty} {v : Term}
    (hR : Kinded Δ R .star) (hA : Kinded Δ A .star)
    (hv : Typed Δ Γ v A) : Typed Δ Γ (returnValue R A v) (C R A) :=
  .lam (.arr hA hR) (.app (.var rfl) (typedRen hv (·+1) (fun _ _ h=>h)))

theorem returnPure {R A : Ty} {v : Term} (h : Pure v) : Pure (returnValue R A v) :=
  .lam (.app (.var _) (pureRen h _))

/-- The ordinary call-by-value continuation application constructor. -/
def applyComp (R A B : Ty) (f x : Term) : Term :=
  .lam (kont R B) (.app (f.ren (·+1))
    (.lam (.arr A (C R B)) (.app (x.ren (·+2))
      (.lam A (.app (.app (.var 1) (.var 0)) (.var 2))))))

theorem applyCompTyped {Δ : List Kind} {Γ : List Ty} {R A B : Ty} {f x : Term}
    (hR : Kinded Δ R .star) (hA : Kinded Δ A .star) (hB : Kinded Δ B .star)
    (hf : Typed Δ Γ f (C R (.arr A (C R B))))
    (hx : Typed Δ Γ x (C R A)) : Typed Δ Γ (applyComp R A B f x) (C R B) :=
  .lam (.arr hB hR) (.app (typedRen hf (·+1) (fun _ _ h=>h))
    (.lam (.arr hA (cKinded hR hB)) (.app (typedRen hx (·+2) (fun _ _ h=>h))
      (.lam hA (.app (.app (.var rfl) (.var rfl)) (.var rfl))))))

theorem applyCompPure {R A B : Ty} {f x : Term} (hf : Pure f) (hx : Pure x) :
    Pure (applyComp R A B f x) :=
  .lam (.app (pureRen hf _) (.lam (.app (pureRen hx _) (.lam (.app (.app (.var _) (.var _)) (.var _))))))

def typeApplyComp (R : Ty) (k : Kind) (b a : Ty) (f : Term) : Term :=
  .lam (kont R (V R (b.plug a))) (.app (f.ren (·+1))
    (.lam (V R (.all k b)) (.app (.spec (.var 0) (V R a)) (.var 1))))

theorem kindSub {Δ Δ' : List Kind} {a : Ty} {k : Kind}
    (h : Kinded Δ a k) (s : Nat→Ty)
    (hs : ∀ i l, Δ[i]?=some l → Kinded Δ' (s i) l) :
    Kinded Δ' (a.sub s) k := by
  induction h generalizing Δ' s with
  | var h => exact hs _ _ h
  | arr _ _ ia ib => exact .arr (ia s hs) (ib s hs)
  | all h ih =>
    apply Kinded.all
    apply ih
    intro i l hi
    cases i with
    | zero => exact .var hi
    | succ i => exact kindWeak (hs i l hi) _
  | lam h ih =>
    apply Kinded.lam
    apply ih
    intro i l hi
    cases i with
    | zero => exact .var hi
    | succ i => exact kindWeak (hs i l hi) _
  | app _ _ iff ia => exact .app (iff s hs) (ia s hs)

theorem kindPlug {Δ : List Kind} {k l : Kind} {a b : Ty}
    (hb : Kinded (k::Δ) b l) (ha : Kinded Δ a k) :
    Kinded Δ (b.plug a) l := by
  apply kindSub hb
  intro i k' hi
  cases i with
  | zero => simp at hi; subst k'; exact ha
  | succ i => exact .var hi

theorem typeApplyCompTyped {Δ : List Kind} {Γ : List Ty} {R : Ty} {k : Kind} {b a : Ty} {f : Term}
    (hR : Kinded Δ R .star) (hb : Kinded (k::Δ) b .star) (ha : Kinded Δ a k)
    (hf : Typed Δ Γ f (C R (V R (.all k b)))) :
    Typed Δ Γ (typeApplyComp R k b a f) (C R (V R (b.plug a))) := by
  have kb : Kinded Δ (b.plug a) .star := by
    exact kindPlug hb ha
  apply Typed.lam (.arr (vKinded kb hR) hR)
  apply Typed.app (typedRen hf (·+1) (fun _ _ h=>h))
  apply Typed.lam (vKinded (.all hb) hR)
  have hs := Typed.spec (Typed.var (Δ:=Δ) (Γ:=V R (.all k b)::kont R (V R (b.plug a))::Γ) (i:=0) rfl)
    (vKinded ha hR)
  change Typed _ _ (.spec (.var 0) (V R a)) ((C (R.ren (·+1)) (V (R.ren (·+1)) b)).plug (V R a)) at hs
  have eq : (C (R.ren (·+1)) (V (R.ren (·+1)) b)).plug (V R a) = C R (V R (b.plug a)) := by
    unfold C
    simp only [Ty.plug,Ty.sub]
    change Ty.arr (.arr ((V (R.ren (·+1)) b).plug (V R a)) ((R.ren (·+1)).plug (V R a))) ((R.ren (·+1)).plug (V R a)) = _
    rw [Ty.plug_lift,← vPlug]
    rfl
  rw [eq] at hs
  exact .app hs (.var rfl)

theorem typeApplyCompPure {R : Ty} {k : Kind} {b a : Ty} {f : Term} (h : Pure f) :
    Pure (typeApplyComp R k b a f) :=
  .lam (.app (pureRen h _) (.lam (.app (.spec (.var _)) (.var _))))

/-- Convert an ordinary Church numeral into the value-CPS Church
numeral. This is the exact finite-iteration formula; no numeral
decoding or oracle is used. -/
def numeralValue (R : Ty) (n : Term) : Term :=
  let R' := R.ren (·+1)
  let X := Ty.var 0
  let F := Ty.arr X (C R' X)
  let G := Ty.arr F (C R' F)
  let Step := Term.lam (C R' X) (.lam (kont R' X)
    (.app (.var 1) (.lam X (.app (.app (.var 5) (.var 0)) (.var 1)))))
  let Base := Term.lam (kont R' X) (.app (.var 0) (.var 1))
  let Iter := Term.app (.app (.spec ((n.tyRen (·+1)).ren (·+4)) (C R' X)) Step) Base
  .gen .star (.lam (kont R' G)
    (.app (.var 0) (.lam F (.lam (kont R' F)
      (.app (.var 0) (.lam X Iter))))))

theorem numeralValueTyped {Δ : List Kind} {Γ : List Ty} {R : Ty} {n : Term}
    (hR : Kinded Δ R .star) (hn : Typed Δ Γ n CN) :
    Typed Δ Γ (numeralValue R n) (V R CN) := by
  let R' := R.ren (·+1)
  let X := Ty.var 0
  let F := Ty.arr X (C R' X)
  let G := Ty.arr F (C R' F)
  have rK : Kinded (.star::Δ) R' .star := kindWeak hR _
  have xK : Kinded (.star::Δ) X .star := .var rfl
  have fK : Kinded (.star::Δ) F .star := .arr xK (cKinded rK xK)
  have gK : Kinded (.star::Δ) G .star := .arr fK (cKinded rK fK)
  let Γ' := Γ.map (fun a=>a.ren (·+1))
  let ctx := X::kont R' F::F::kont R' G::Γ'
  have hn' : Typed (.star::Δ) Γ' (n.tyRen (·+1)) CN :=
    typedTyRen hn (·+1) (fun _ _ h=>h)
  have hn'' : Typed (.star::Δ) ctx ((n.tyRen (·+1)).ren (·+4)) CN :=
    typedRen hn' (·+4) (fun _ _ h=>h)
  have specN : Typed (.star::Δ) ctx (.spec ((n.tyRen (·+1)).ren (·+4)) (C R' X))
      (.arr (.arr (C R' X) (C R' X)) (.arr (C R' X) (C R' X))) :=
    .spec hn'' (cKinded rK xK)
  have stepT : Typed (.star::Δ) ctx
      (.lam (C R' X) (.lam (kont R' X)
        (.app (.var 1) (.lam X (.app (.app (.var 5) (.var 0)) (.var 1))))))
      (.arr (C R' X) (C R' X)) :=
    .lam (cKinded rK xK) (.lam (.arr xK rK)
      (.app (.var rfl) (.lam xK (.app (.app (.var rfl) (.var rfl)) (.var rfl)))))
  have baseT : Typed (.star::Δ) ctx (.lam (kont R' X) (.app (.var 0) (.var 1))) (C R' X) :=
    .lam (.arr xK rK) (.app (.var rfl) (.var rfl))
  have iterT := Typed.app (Typed.app specN stepT) baseT
  exact .gen (.lam (.arr gK rK) (.app (.var rfl) (.lam fK
    (.lam (.arr fK rK) (.app (.var rfl) (.lam xK iterT))))))

theorem numeralValuePure {R : Ty} {n : Term} (h : Pure n) : Pure (numeralValue R n) := by
  unfold numeralValue
  repeat first
    | exact pureRen (pureTyRen h _) _
    | apply Pure.lam
    | apply Pure.gen
    | apply Pure.app
    | apply Pure.spec
    | apply Pure.var

def askComp (R A : Ty) (f one plus sum : Term) : Term :=
  .lam (kont R A) (.app (f.ren (·+1))
    (.lam (.arr (V R CN) (C R A))
      (.app (.app (plus.ren (·+2))
        (.app (sum.ren (·+2)) (.lam CN
          (.app (.app (.var 1) (numeralValue R (.var 0))) (.var 2)))))
        (one.ren (·+2)))))

theorem askCompTyped {Δ : List Kind} {Γ : List Ty} {R A : Ty} {f one plus sum : Term}
    (hR : Kinded Δ R .star) (hA : Kinded Δ A .star)
    (hf : Typed Δ Γ f (C R (.arr (V R CN) (C R A))))
    (hone : Typed Δ Γ one R)
    (hplus : Typed Δ Γ plus (.arr R (.arr R R)))
    (hsum : Typed Δ Γ sum (.arr (.arr CN R) R)) :
    Typed Δ Γ (askComp R A f one plus sum) (C R A) := by
  have nK : Kinded Δ CN .star :=
    .all (.arr (.arr (.var rfl) (.var rfl)) (.arr (.var rfl) (.var rfl)))
  have vK := vKinded nK hR
  exact .lam (.arr hA hR) (.app (typedRen hf (·+1) (fun _ _ h=>h))
    (.lam (.arr vK (cKinded hR hA))
      (.app (.app (typedRen hplus (·+2) (fun _ _ h=>h))
        (.app (typedRen hsum (·+2) (fun _ _ h=>h))
          (.lam nK (.app (.app (.var rfl) (numeralValueTyped hR (.var rfl))) (.var rfl)))))
        (typedRen hone (·+2) (fun _ _ h=>h)))))

theorem askCompPure {R A : Ty} {f one plus sum : Term}
    (hf : Pure f) (hone : Pure one) (hplus : Pure plus) (hsum : Pure sum) :
    Pure (askComp R A f one plus sum) := by
  unfold askComp
  repeat first
    | exact pureRen hf _
    | exact pureRen hone _
    | exact pureRen hplus _
    | exact pureRen hsum _
    | exact numeralValuePure (.var 0)
    | apply Pure.lam
    | apply Pure.app
    | apply Pure.var

#print axioms askCompTyped
#print axioms askCompPure
#print axioms numeralValueTyped
#print axioms numeralValuePure
#print axioms returnTyped
#print axioms applyCompTyped
#print axioms typeApplyCompTyped
end NativeLongAsk.OrderCPS