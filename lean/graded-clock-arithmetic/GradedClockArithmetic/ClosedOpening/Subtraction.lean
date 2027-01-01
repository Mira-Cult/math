import GradedClocks.ClosedOpening.Numerical.Interface
import L2Logic.PRGraphAddition
import L2Logic.ArithmeticOrderLemmas
import L2Logic.ArithmeticTrichotomy
import L2Logic.PRWellFoundedness

/-!
# Truncated subtraction in the object arithmetic of the board checker

Search terms · PR graph | saturating subtraction | predecessor |
order test | alpha normalization | numerical induction

The recursion argument of `minus` is first. In particular, the program
on `(a,b)` computes the truncated difference of `b` and `a`. The
derivations below use arithmetic induction in the L2 Hilbert calculus.
-/

set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical
open L2Logic L2Logic.L2 L2Logic.ACA0.Context L2Logic.ACA0.PRWellFoundedness
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code LogicCommon.Hilbert

variable {T : L2.Form → Prop} {Γ : List L2.Form}

theorem predGraphZero : D T Γ (graph pred (Fin.cases .zero Fin.elim0) .zero) :=
  graphRecZeroIntro .zero (.proj 1) Fin.elim0 .zero (eqRefl _)

theorem predGraphSucc (z : Term) :
    D T Γ (graph pred (Fin.cases (.succ z) Fin.elim0) z) := by
  apply withGraphValue pred (Fin.cases (motive:=fun _ => Term) z Fin.elim0) _ []
  intro y _ prev
  exact graphRecSuccIntro .zero (.proj 1) Fin.elim0 z (.var y) z prev (eqRefl _)

private theorem minusStep {x y z w : Term}
    (h : D T Γ (graph minus (pairTerms x y) z))
    (p : D T Γ (graph pred (Fin.cases (motive:=fun _ => Term) z Fin.elim0) w)) :
    D T Γ (graph minus (pairTerms (.succ x) y) w) := by
  apply graphRecSuccIntro (.proj 0) (one pred (.proj 0)) (Fin.cases (motive:=fun _ => Term) y Fin.elim0) x z w h
  exact graphCompIntro pred (fun _ => .proj 0) (Fin.cases (motive:=fun _ => Term) z (pairTerms x y))
    (Fin.cases (motive:=fun _ => Term) z Fin.elim0) w (fun i => Fin.cases (eqRefl _) (fun j => Fin.elim0 j) i) p

private theorem minusRw {x y x' y' z : Term}
    (e : D T Γ (.eq x x')) (f : D T Γ (.eq y y'))
    (h : D T Γ (graph minus (pairTerms x y) z)) :
    D T Γ (graph minus (pairTerms x' y') z) :=
  graphEqArgs minus (pairTerms x y) (pairTerms x' y') z (fun i => Fin.cases e
    (fun j => Fin.cases f (fun k => Fin.elim0 k) j) i) h

private theorem minusBase (z : Term) :
    D T Γ (graph minus (pairTerms .zero (.add .zero z)) z) := by
  have e : D T Γ (.eq (.add .zero z) z) := liftPA (zero_add z)
  exact graphRecZeroIntro (m:=1) (.proj 0) (one pred (.proj 0))
    (Fin.cases (motive:=fun _ => Term) (Term.add .zero z) Fin.elim0) z e

private def diffAdd (x z : Term) : L2.Form :=
  graph minus (pairTerms x (.add x z)) z

private theorem diffAddSubst (x z : Term) (v : Nat) (t : Term) (n : Nat)
    (vn : v < n) (hp : NamesBelow (diffAdd x z) n)
    (hq : NamesBelow (diffAdd (x.subst v t) (z.subst v t)) n) :
    (alphaNormalize (diffAdd x z) n).subst0 v t =
      alphaNormalize (diffAdd (x.subst v t) (z.subst v t)) n := by
  have args : (fun i => (pairTerms x (.add x z) i).subst v t) =
      pairTerms (x.subst v t) (.add (x.subst v t) (z.subst v t)) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
  have e := graphNormRecompile minus (pairTerms x (.add x z)) z v t n vn hp
    (by rw [args]; exact hq)
  rw [args] at e
  exact e

/-- The induction invariant at `x` quantifies over the **entire** remainder.
The successor step specializes it at `z+1`, then takes one predecessor. -/
theorem minusGraphAdd (a b : Term) :
    D T Γ (graph minus (pairTerms a (.add a b)) b) := by
  let w := freshVar a.vars
  have wa : w ∉ a.vars := freshVar_not_mem _
  let v := w + 1
  have wv : w ≠ v := by omega
  let x := Term.var v
  let z := Term.var w
  let P := diffAdd x z
  let Z := diffAdd .zero z
  let S := diffAdd (.succ x) z
  let R := diffAdd x (.succ z)
  let A := diffAdd a z
  let B := diffAdd a b
  let names (F : L2.Form) := F.freeNumVars ++ boundNums F
  let used := v :: w :: (a.vars ++ b.vars ++ names P ++ names Z ++ names S ++
    names R ++ names A ++ names B)
  let n := freshVar used
  have low (i : Nat) (hi : i ∈ used) : i < n := by
    unfold n freshVar
    have := le_maxVar hi
    omega
  have vn := low v (by simp [used])
  have wn := low w (by simp [used])
  have an : ∀ i ∈ a.vars, i < n := fun i h => low i (by simp [used,h])
  have bn : ∀ i ∈ b.vars, i < n := fun i h => low i (by simp [used,h])
  have hp : NamesBelow P n := fun i h => low i (by change i ∈ names P at h; simp [used,h])
  have hz : NamesBelow Z n := fun i h => low i (by change i ∈ names Z at h; simp [used,h])
  have hs : NamesBelow S n := fun i h => low i (by change i ∈ names S at h; simp [used,h])
  have hr : NamesBelow R n := fun i h => low i (by change i ∈ names R at h; simp [used,h])
  have ha : NamesBelow A n := fun i h => low i (by change i ∈ names A at h; simp [used,h])
  have hb : NamesBelow B n := fun i h => low i (by change i ∈ names B at h; simp [used,h])
  let Q := L2.Form.all0 w (alphaNormalize P n)
  have substX (t : Term) (ht : NamesBelow (diffAdd t z) n) :
      Q.subst0 v t = .all0 w (alphaNormalize (diffAdd t z) n) := by
    have e := diffAddSubst x z v t n vn hp (by
      simpa only [x,z,Term.subst, ite_true, ite_eq_right wv] using ht)
    simp only [Q,L2.Form.subst0,ite_eq_right wv]
    apply congrArg (L2.Form.all0 w)
    simpa only [x,z,Term.subst,ite_true,ite_eq_right wv] using e
  have base : D T [] (Q.subst0 v .zero) := by
    rw [substX _ hz]
    apply gen0 _ (by simp)
    apply mp (alphaSpec (T:=T) Z n hz).2.1
    exact minusBase z
  have step : D T [Q] (Q.subst0 v (.succ x)) := by
    rw [substX _ hs]
    apply gen0 _ (by simp [Q,L2.Form.freeNumVars])
    have ih : D T [Q] (.all0 w (alphaNormalize P n)) := hyp (by simp [Q])
    have old := all0Elim ih (.succ z) (alphaSafeBelow P n w (.succ z) (by
      simpa [z,Term.vars] using wn))
    have e : (alphaNormalize P n).subst0 w (.succ z) = alphaNormalize R n := by
      have q := diffAddSubst x z w (.succ z) n wn hp (by
        simpa only [R,x,z,Term.subst,ite_true,ite_eq_right (Ne.symm wv)] using hr)
      simpa only [R,x,z,Term.subst,ite_true,ite_eq_right (Ne.symm wv)] using q
    rw [e] at old
    have prev := mp (weaken (alphaSpec (T:=T) R n hr).2.2 (by simp)) old
    have y : D T [Q] (.eq (.add x (.succ z)) (.add (.succ x) z)) :=
      eqTrans (lift (.ax (.pa4 x z))) (eqSymm (liftPA (succ_add x z)))
    apply mp (weaken (alphaSpec (T:=T) S n hs).2.1 (by simp))
    exact minusRw (eqRefl _) y (minusStep prev (predGraphSucc z))
  have arith : IsArith Q := arithAlpha P n (L2Logic.CodedOmega.Arithmetic.ofPA_arith _)
  have all : D T [] (.all0 v Q) := induction arith
    (.inr ⟨by simp [Term.vars], alphaSafeBelow P n v .zero (by simp [Term.vars])⟩)
    (.inr ⟨by simp [Term.vars,wv], alphaSafeBelow P n v (.succ x) (by
      simpa [Term.vars,x] using vn)⟩) base step (by simp)
  have ha' := all0Elim all a (.inr ⟨wa,alphaSafeBelow P n v a an⟩)
  rw [substX _ ha] at ha'
  have hb' := all0Elim ha' b (alphaSafeBelow A n w b bn)
  have e : (alphaNormalize A n).subst0 w b = alphaNormalize B n := by
    have q := diffAddSubst a z w b n wn ha (by
      simpa only [B,z,Term.subst,ite_true,term_subst_of_not_mem a w b wa] using hb)
    simpa only [B,z,Term.subst,ite_true,term_subst_of_not_mem a w b wa] using q
  rw [e] at hb'
  exact weaken (mp (alphaSpec (T:=T) B n hb).2.2 hb') (by simp)

theorem minusGraphSelf (a : Term) :
    D T Γ (graph minus (pairTerms a a) .zero) :=
  minusRw (eqRefl _) (lift (.ax (.pa3 a))) (minusGraphAdd a .zero)

/-- Beyond equality, every additional predecessor preserves zero. -/
theorem minusGraphPast (a b : Term) :
    D T Γ (graph minus (pairTerms (.add a b) a) .zero) := by
  let v := freshVar a.vars
  have va : v ∉ a.vars := freshVar_not_mem _
  let ts := pairTerms (.add a (.var v)) a
  have sub (t : Term) :
      (fun i => (ts i).subst v t) = pairTerms (.add a t) a := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
    · change (Term.add a (.var v)).subst v t = _
      simp [Term.subst, term_subst_of_not_mem a v t va, pairTerms]
    · exact term_subst_of_not_mem a v t va
  have base : D T [] (graph minus (fun i => (ts i).subst v .zero) .zero) := by
    rw [sub]
    exact minusRw (eqSymm (lift (.ax (.pa3 a)))) (eqRefl _) (minusGraphSelf a)
  have step : D T [] (.imp (graph minus ts .zero)
      (graph minus (fun i => (ts i).subst v (.succ (.var v))) .zero)) := by
    rw [sub]
    apply introImp
    have old : D T [graph minus ts .zero] (graph minus ts .zero) := hyp (by simp)
    exact minusRw (eqSymm (lift (.ax (.pa4 a (.var v))))) (eqRefl _)
      (minusStep old predGraphZero)
  have h := graphInduction minus ts .zero v b base step
  rw [sub] at h
  exact weaken h (by simp)

/-- Exact zero criterion for the program used by `sub b a` and `ltIf a b`.
Neither argument needs to be a numeral, or to be bounded. -/
theorem minusGraphZero (a b : Term) :
    D T Γ (.iff (graph minus (pairTerms a b) .zero) (.neg (.lt a b))) := by
  let G := graph minus (pairTerms a b) .zero
  have nonzero : D T Γ (.imp (.lt a b) (.neg G)) := by
    apply introImp
    let Δ := Γ ++ [.lt a b]
    apply withDifference (t:=a) (u:=b) (hyp (by simp))
    intro d
    let Δ' := Δ ++ [.eq b (.add a (.succ (.var d)))]
    let H := under T Δ'
    have clash : D T Δ' (.imp G (.eq (.succ (.var d)) .zero)) := by
      apply introImp
      have f : D T (Δ' ++ [G]) (.eq b (.add a (.succ (.var d)))) :=
        hyp (by simp [Δ'])
      have h : D T (Δ' ++ [G]) G := hyp (by simp)
      exact compileFunctional minus _ (pairTerms a b) _ _
        (minusRw (eqRefl a) (eqSymm f) (minusGraphAdd a (.succ (.var d)))) h
    exact H.mp (H.contrapos clash) (lift (.ax (.pa1 (.var d))))
  apply iffIntro
  · let H := under T Γ
    exact H.imp_syl (H.dni G) (H.contrapos nonzero)
  · apply introImp
    let Δ := Γ ++ [.neg (.lt a b)]
    let H := under T Δ
    have eq : D T Δ (.imp (.eq a b) G) := by
      apply introImp
      exact minusRw (eqRefl a) (hyp (by simp)) (minusGraphSelf a)
    have lt : D T Δ (.imp (.lt a b) G) :=
      H.mp (H.ex_falso _ _) (show D T Δ (.neg (.lt a b)) from hyp (by simp [Δ]))
    have gt : D T Δ (.imp (.lt b a) G) := by
      apply introImp
      apply withDifference (t:=b) (u:=a) (hyp (by simp))
      intro d
      exact minusRw (eqSymm (hyp (by simp))) (eqRefl b)
        (minusGraphPast b (.succ (.var d)))
    exact H.mp (H.or_elim eq (H.or_elim lt gt)) (lift (compareTotal a b))


end Aperture.Graded.Port.Numerical
