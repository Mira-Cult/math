import Lean
import C1Interpolation

namespace C1WitnessBound
open C1Interpolation

def leaves : Term → Nat
  | .x => 1
  | .app a b => leaves a + leaves b

theorem leaves_pos (t : Term) : 0 < leaves t := by
  induction t with
  | x => decide
  | app a b ia ib => simp [leaves]; omega

theorem leaves_subst (q t : Term) :
    leaves (Term.subst q t) = leaves q * leaves t := by
  induction t with
  | x => simp [Term.subst,leaves]
  | app a b ia ib => simp [Term.subst,leaves,ia,ib,Nat.mul_add]

theorem leaves_herring (n : Nat) : leaves (herring n) = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [herring,leaves,ih,Nat.add_comm]

def stage : Term → Nat → Nat
  | .x, m => 2*m+1
  | .app u v, m => stage v (stage u m)

theorem stage_exact (t : Term) (m : Nat) :
    stage t m+1 = 2^(leaves t)*(m+1) := by
  induction t generalizing m with
  | x => simp [stage, leaves]; omega
  | app a b ia ib =>
    change stage b (stage a m)+1 = 2^(leaves a+leaves b)*(m+1)
    rw [ib,ia,Nat.pow_add]
    ac_rfl

theorem stage_ge (t : Term) (m : Nat) : m ≤ stage t m := by
  induction t generalizing m with
  | x => simp [stage]; omega
  | app a b ia ib => exact Nat.le_trans (ia m) (ib (stage a m))

def termIter (a : Term) : Nat → Term → Term
  | 0,z => z
  | n+1,z => .app a (termIter a n z)

def baseR (m : Nat) : Term := termIter (.app (herring m) .x) m (herring m)
def baseC (m : Nat) : Term := termIter (.app (herring m) .x) m .x

def witness : Term → Nat → Term × Term
  | .x,m => (baseR m,baseC m)
  | .app u v,m =>
    let k := stage u m
    let l := stage v k
    let U := witness u m
    let V := witness v k
    let rU := Term.subst (herring (l-k)) U.1
    (.app rU V.1, .app rU (Term.subst V.2 U.2))

universe u
variable {α : Type u}
variable (op : α → α → α)
local infixl:70 " ⋆ " => op
variable (ld : ∀ a b c : α, op a (op b c) = op (op a b) (op a c))

theorem eval_termIter (x : α) (a z : Term) (n : Nat) :
    Term.eval op x (termIter a n z) = leftIter op (Term.eval op x a) n (Term.eval op x z) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [termIter,Term.eval,leftIter,ih]

theorem eval_baseR (x : α) (m : Nat) :
    Term.eval op x (baseR m) = baseRoot op x m := by
  simp [baseR,eval_termIter,Term.eval,eval_herring,baseRoot]

theorem eval_baseC (x : α) (m : Nat) :
    Term.eval op x (baseC m) = basePreimage op x m := by
  simp [baseC,eval_termIter,Term.eval,eval_herring,basePreimage]

include ld in
theorem uword_add (x : α) (a b : Nat) :
    uword op (uword op x a) b = uword op x (a+b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← square_uword op ld,ih,square_uword op ld,Nat.add_assoc]

include ld in
theorem witness_correct (w : Term) (m : Nat) (x : α) :
    let K := stage w m
    let P := witness w m
    Term.eval op x P.1 ⋆ Term.eval op x P.1 = Term.eval op (uword op x K) w ∧
    Term.eval op x P.1 ⋆ Term.eval op x P.2 = uword op x (K-m) := by
  induction w generalizing m x with
  | x =>
    change Term.eval op x (baseR m) ⋆ Term.eval op x (baseR m) = uword op x (2*m+1) ∧
      Term.eval op x (baseR m) ⋆ Term.eval op x (baseC m) = uword op x (2*m+1-m)
    rw [eval_baseR,eval_baseC,show 2*m+1-m=m+1 by omega]
    exact ⟨root_squares op ld x m,root_divides op ld x m⟩
  | app u v iu iv =>
    let k := stage u m
    let l := stage v k
    let U := witness u m
    let V := witness v k
    let y := uword op x (l-k)
    let ru := Term.eval op y U.1
    let cu := Term.eval op y U.2
    let rv := Term.eval op x V.1
    let cv := Term.eval op x V.2
    let d := Term.eval op cv U.2
    have hk : m≤k := stage_ge u m
    have hl : k≤l := stage_ge v k
    have e1 : uword op y k = uword op x l := by
      change uword op (uword op x (l-k)) k = _
      rw [uword_add op ld,show l-k+k=l by omega]
    have e2 : uword op y (k-m) = uword op x (l-m) := by
      change uword op (uword op x (l-k)) (k-m) = _
      rw [uword_add op ld,show l-k+(k-m)=l-m by omega]
    have hU := iu m y
    change ru ⋆ ru = Term.eval op (uword op y k) u ∧ ru ⋆ cu = uword op y (k-m) at hU
    rw [e1,e2] at hU
    have hV := iv k x
    change rv ⋆ rv = Term.eval op (uword op x l) v ∧ rv ⋆ cv = y at hV
    have hc : rv ⋆ d = cu := by
      change rv ⋆ Term.eval op cv U.2 = _
      rw [eval_left_hom op ld,hV.2]
    have hgi : ru ⋆ uword op cu m = uword op x l := by
      rw [uword_left_hom op ld,hU.2,uword_add op ld,show l-m+m=l by omega]
    have hvr : ru ⋆ Term.eval op (uword op cu m) v = Term.eval op (uword op x l) v := by
      rw [eval_left_hom op ld,hgi]
    have hru : Term.eval op x (Term.subst (herring (l-k)) U.1) = ru := by
      rw [eval_subst,eval_herring]
    have hd : Term.eval op x (Term.subst V.2 U.2) = d := by rw [eval_subst]
    change (Term.eval op x (Term.subst (herring (l-k)) U.1) ⋆ rv) ⋆
      (Term.eval op x (Term.subst (herring (l-k)) U.1) ⋆ rv) =
      Term.eval op (uword op x l) u ⋆ Term.eval op (uword op x l) v ∧
      (Term.eval op x (Term.subst (herring (l-k)) U.1) ⋆ rv) ⋆
      (Term.eval op x (Term.subst (herring (l-k)) U.1) ⋆ Term.eval op x (Term.subst V.2 U.2)) =
      uword op x (l-m)
    rw [hru,hd]
    constructor
    · calc
        _ = ru ⋆ (rv ⋆ rv) := (ld _ _ _).symm
        _ = ru ⋆ Term.eval op (uword op x l) v := by rw [hV.1]
        _ = (ru ⋆ ru) ⋆ Term.eval op (uword op x l) v := by rw [← hvr,ld]
        _ = _ := by rw [hU.1]
    · rw [← ld,hc,hU.2]

#print axioms witness_correct

theorem leaves_iter (a z : Term) (n : Nat) :
    leaves (termIter a n z) = n * leaves a + leaves z := by
  induction n with
  | zero => simp [termIter]
  | succ n ih =>
    change leaves a + leaves (termIter a n z) = (n+1)*leaves a+leaves z
    rw [ih,Nat.add_mul]
    omega

theorem leaves_baseR (m : Nat) : leaves (baseR m) = m*(m+2)+(m+1) := by
  simp [baseR,leaves_iter,leaves,leaves_herring]
theorem leaves_baseC (m : Nat) : leaves (baseC m) = m*(m+2)+1 := by
  simp [baseC,leaves_iter,leaves,leaves_herring]

theorem base_bound (m : Nat) :
    leaves (baseR m) ≤ (2*m+3)^2 ∧ leaves (baseC m) ≤ (2*m+3)^2 := by
  rw [leaves_baseR,leaves_baseC]
  have h1 : m*(m+2)+(m+1) ≤ (m+1)*(m+2) := by
    rw [Nat.add_mul]
    omega
  have h2 : m*(m+2)+1 ≤ (m+1)*(m+2) := by
    rw [Nat.add_mul]
    omega
  have h3 : (m+1)*(m+2) ≤ (2*m+3)^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact ⟨Nat.le_trans h1 h3,Nat.le_trans h2 h3⟩

def bound (t : Term) (m : Nat) : Nat := (stage t m+2)^(3*leaves t-1)

theorem witness_bound (t : Term) (m : Nat) :
    leaves (witness t m).1 ≤ bound t m ∧ leaves (witness t m).2 ≤ bound t m := by
  induction t generalizing m with
  | x => exact base_bound m
  | app u v iu iv =>
    let k := stage u m
    let l := stage v k
    let U := witness u m
    let V := witness v k
    let B := l+2
    let eu := 3*leaves u-1
    let ev := 3*leaves v-1
    let E := 3*(leaves u+leaves v)-2
    have hk : k≤l := stage_ge v k
    have hBu : k+2≤B := by dsimp [B]; omega
    have hu := iu m
    change leaves U.1 ≤ (k+2)^eu ∧ leaves U.2 ≤ (k+2)^eu at hu
    have hv := iv k
    change leaves V.1 ≤ B^ev ∧ leaves V.2 ≤ B^ev at hv
    have hu1 := Nat.le_trans hu.1 (Nat.pow_le_pow_left hBu eu)
    have hu2 := Nat.le_trans hu.2 (Nat.pow_le_pow_left hBu eu)
    have plu := leaves_pos u
    have plv := leaves_pos v
    have hp : B>0 := by dsimp [B]; omega
    have h2 : 2≤B := by dsimp [B]; omega
    have he1 : eu+1≤E := by dsimp [eu,E]; omega
    have he2 : ev≤E := by dsimp [ev,E]; omega
    have he3 : ev+eu=E := by dsimp [ev,eu,E]; omega
    have hreach : l-k+1≤B := by dsimp [B]; omega
    have hr : leaves (Term.subst (herring (l-k)) U.1) ≤ B^E := by
      rw [leaves_subst, leaves_herring]
      calc
        _ ≤ B*B^eu := Nat.mul_le_mul hreach hu1
        _ = B^(eu+1) := by rw [Nat.pow_succ,Nat.mul_comm]
        _ ≤ B^E := Nat.pow_le_pow_right hp he1
    have hv1 : leaves V.1 ≤ B^E := Nat.le_trans hv.1 (Nat.pow_le_pow_right hp he2)
    have hd : leaves (Term.subst V.2 U.2) ≤ B^E := by
      rw [leaves_subst]
      calc
        _ ≤ B^ev * B^eu := Nat.mul_le_mul hv.2 hu2
        _ = B^E := by rw [← Nat.pow_add,he3]
    have habs : B^E + B^E ≤ B^(3*(leaves u+leaves v)-1) := by
      have hinc : 3*(leaves u+leaves v)-1=E+1 := by dsimp [E]; omega
      rw [hinc,Nat.pow_succ,← Nat.mul_two]
      exact Nat.mul_le_mul_left _ h2
    change leaves (Term.subst (herring (l-k)) U.1) + leaves V.1 ≤
      B^(3*(leaves u+leaves v)-1) ∧
      leaves (Term.subst (herring (l-k)) U.1) + leaves (Term.subst V.2 U.2) ≤
      B^(3*(leaves u+leaves v)-1)
    exact ⟨Nat.le_trans (Nat.add_le_add hr hv1) habs,
      Nat.le_trans (Nat.add_le_add hr hd) habs⟩

theorem witness_bound_closed (t : Term) (m : Nat) :
    leaves (witness t m).1 ≤ (2^(leaves t)*(m+1)+1)^(3*leaves t-1) ∧
    leaves (witness t m).2 ≤ (2^(leaves t)*(m+1)+1)^(3*leaves t-1) := by
  have h := witness_bound t m
  unfold bound at h
  have he : stage t m+2=2^(leaves t)*(m+1)+1 := by
    have hs := stage_exact t m
    omega
  rwa [he] at h

#print axioms stage_exact
#print axioms witness_bound_closed

-- The right-spine depth is an LD-invariant via this concrete Nat magma.
def rho : Term → Nat
  | .x => 0
  | .app _ b => rho b+1

def rhoMul (_a b : Nat) : Nat := b+1
theorem rho_ld (a b c : Nat) :
    rhoMul a (rhoMul b c) = rhoMul (rhoMul a b) (rhoMul a c) := rfl

theorem eval_rho (t : Term) : Term.eval rhoMul 0 t = rho t := by
  induction t with
  | x => rfl
  | app a b ia ib => simp [Term.eval,rhoMul,rho,ib]

theorem uword_rho (n : Nat) : uword rhoMul 0 n = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [uword_succ,ih]; rfl

theorem witness_rho (w : Term) (m : Nat) :
    rho (witness w m).2+1 = stage w m-m := by
  have h := (witness_correct rhoMul rho_ld w m 0).2
  change rhoMul (Term.eval rhoMul 0 (witness w m).1)
    (Term.eval rhoMul 0 (witness w m).2) = uword rhoMul 0 (stage w m-m) at h
  rw [eval_rho,eval_rho,uword_rho] at h
  exact h

variable (cancel : ∀ a b c : α, op a b = op a c → b=c)
include ld cancel in
theorem inverse_term (w : Term) (x : α) :
    let q := (witness w 0).2
    Term.eval op x (.app (Term.subst q w) q) =
      uword op x (rho q+1) := by
  let R := (witness w 0).1
  let Q := (witness w 0).2
  let r := Term.eval op x R
  let c := Term.eval op x Q
  let K := stage w 0
  have h := witness_correct op ld w 0 x
  change r ⋆ r = Term.eval op (uword op x K) w ∧
    r ⋆ c = uword op x (K-0) at h
  rw [Nat.sub_zero] at h
  have he : r ⋆ Term.eval op c w = r ⋆ r := by
    rw [eval_left_hom op ld,h.2,←h.1]
  have hq := cancel r _ _ he
  change Term.eval op x (Term.subst Q w) ⋆ c = _
  rw [eval_subst]
  change Term.eval op c w ⋆ c = _
  rw [hq,h.2,witness_rho,Nat.sub_zero]

example : stage (.app .x (.app .x .x)) 0 = 7 := by decide
example : leaves (baseR 4) = 29 := by decide
example : leaves (baseC 4) = 25 := by decide

#print axioms witness_rho
#print axioms inverse_term
end C1WitnessBound

