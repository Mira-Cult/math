import PALogic.PATrace
import AperturePrimitive

/-! Arithmetic graphs of arbitrary public-clock PR programs. This is
    correctness in the standard natural numbers. No representation claim
    inside PA, no second-order recursion graph. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Pred
open Aperture.Bridge
open PALogic.PATrace Spec.TraceEncoding

abbrev V (n : Nat) := Fin n → Nat

def ok (k n : Nat) := n < k ∧ n ≠ 11
def good {n : Nat} (k : Nat) (x : V n) := ∀ i, ok k (x i)

def allOf : (m : Nat) → (Fin m → Form) → Form
  | 0, _ => .top
  | m+1, p => .and (p 0) (allOf m (fun j => p j.succ))

theorem allOf_iff (m : Nat) (f : Fin m → Form) (ρ : Env) :
    (allOf m f).holds ρ ↔ ∀ i, (f i).holds ρ := by
  induction m with
  | zero => simp [allOf,Form.top,Form.holds]
  | succ m ih =>
    rw [allOf,and_holds,ih]
    exact ⟨fun h i => Fin.cases h.1 h.2 i, fun h => ⟨h 0, fun i => h i.succ⟩⟩

def many : (m k : Nat) → Form → Form
  | 0, _, f => f
  | m+1, k, f => .ex k (many m (k+1) f)

def put : (m k : Nat) → V m → Env → Env
  | 0, _, _, ρ => ρ
  | m+1, k, v, ρ => put m (k+1) (fun i => v i.succ) (ρ.update k (v 0))

theorem many_iff (m k : Nat) (f : Form) (ρ : Env) :
    (many m k f).holds ρ ↔ ∃ v, f.holds (put m k v ρ) := by
  induction m generalizing k ρ with
  | zero => exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ m ih =>
    rw [many,ex_holds]
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨v,hv⟩ := (ih _ _).mp h
      exact ⟨cons x v,hv⟩
    · rintro ⟨v,h⟩
      exact ⟨v 0,(ih _ _).mpr ⟨fun i => v i.succ,h⟩⟩

theorem before {m k i : Nat} (v : V m) (ρ : Env) (hi : i < k) :
    put m k v ρ i = ρ i := by
  induction m generalizing k ρ with
  | zero => rfl
  | succ m ih =>
    rw [put,ih _ _ (by omega)]
    simp [Env.update, Nat.ne_of_lt hi]

theorem atSlot {m k : Nat} (v : V m) (ρ : Env) (i : Fin m) :
    put m k v ρ (k+i.val) = v i := by
  induction m generalizing k ρ with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [put,Fin.val_zero,Nat.add_zero]
      rw [before _ _ (by omega)]
      simp [Env.update]
    | succ j =>
      simp only [put,Fin.val_succ]
      rw [show k+(j.val+1)=k+1+j.val by omega]
      exact ih _ _ j

def val {n : Nat} (ρ : Env) (x : V n) : V n := fun i => ρ (x i)

theorem valPut {m n k : Nat} (v : V m) (ρ : Env) {x : V n} (h : good k x) :
    val (put m k v ρ) x = val ρ x :=
  funext (fun i => before _ _ (h i).1)

theorem rec_iff (a : Nat) (s : Nat → Nat → Nat) (n y : Nat) :
    (∃ b c,
      (∀ z, z = a → betaSlot b c 0 z) ∧
      (∀ i r z, i < n → betaSlot b c i r → z = s i r → betaSlot b c (i+1) z) ∧
      betaSlot b c n y) ↔ y = Nat.rec a s n := by
  constructor
  · rintro ⟨b,c,base,next,last⟩
    have E (i : Nat) (hi : i ≤ n) : betaSlot b c i (Nat.rec a s i) := by
      induction i with
      | zero => exact base _ rfl
      | succ j ih => exact next j _ _ hi (ih (by omega)) rfl
    exact ((betaSlot_exact _ _ _ _).mp last).trans
      ((betaSlot_exact _ _ _ _).mp (E n (Nat.le_refl _))).symm
  · intro h
    obtain ⟨b,c,t⟩ := finiteBeta (Nat.rec a s) n
    refine ⟨b,c,fun z hz => hz.symm ▸ t 0 (Nat.zero_le _),?_,h.symm ▸ t n (Nat.le_refl _)⟩
    rintro i r z less prev rfl
    have q := ((betaSlot_exact _ _ _ _).mp prev).trans
      ((betaSlot_exact _ _ _ _).mp (t i (by omega))).symm
    rw [q]
    exact t (i+1) less

def tab (k x y : Nat) (base step : Form) : Form :=
  let β := betaForm (.var k) (.var (k+1))
  let i := Term.var (k+2)
  let r := Term.var (k+3)
  let z := Term.var (k+4)
  .ex k (.ex (k+1)
    (.and (.all (k+2) (.imp base (β .zero i)))
      (.and (.all (k+2) (.all (k+3) (.all (k+4)
        (.imp (.lt i (.var x)) (.imp (β i r) (.imp step (β (.succ i) z)))))))
        (β (.var x) (.var y)))))

theorem tab_iff {k x y : Nat} {base step : Form} (ρ : Env)
    (hk : 11 < k) (hx : ok k x) (hy : ok k y)
    (a : Nat) (s : Nat → Nat → Nat)
    (E : ∀ b c z, base.holds (((ρ.update k b).update (k+1) c).update (k+2) z) ↔ z=a)
    (F : ∀ b c i r z, step.holds (((((ρ.update k b).update (k+1) c).update (k+2) i).update (k+3) r).update (k+4) z) ↔ z=s i r) :
    (tab k x y base step).holds ρ ↔ ρ y = Nat.rec a s (ρ x) := by
  have xv := hx.1
  have yv := hy.1
  rw [←rec_iff,tab,ex_holds]
  apply exists_congr
  intro b
  rw [ex_holds]
  apply exists_congr
  intro c
  rw [and_holds,and_holds]
  apply and_congr
  · rw [Form.holds]
    apply forall_congr'
    intro z
    rw [Form.holds,E,betaForm_exact]
    all_goals simp [Term.vars,Term.eval,Env.update] <;> omega
  apply and_congr
  · rw [Form.holds]
    apply forall_congr'
    intro i
    rw [Form.holds]
    apply forall_congr'
    intro r
    rw [Form.holds]
    apply forall_congr'
    intro z
    rw [Form.holds,Form.holds,Form.holds,Form.holds,F,betaForm_exact,betaForm_exact]
    all_goals simp [Term.vars,Term.eval,Env.update,show x ≠ k by omega,show x ≠ k+1 by omega,
      show x ≠ k+2 by omega,show x ≠ k+3 by omega,show x ≠ k+4 by omega] <;> omega
  rw [betaForm_exact]
  all_goals simp [Term.vars,Term.eval,Env.update,Ne.symm hx.2,Ne.symm hy.2,show x ≠ k by omega,
    show x ≠ k+1 by omega,show y ≠ k by omega,show y ≠ k+1 by omega] <;> omega

end PALogic.Spec.PA.Pred

namespace PALogic.Spec.PA.Pred
open Aperture.Bridge
open PALogic.PATrace

def graph {n : Nat} : PR n → Nat → V n → Nat → Form
  | .zero, _, _, y => .eq (.var y) .zero
  | .succ, _, x, y => .eq (.var y) (.succ (.var (x 0)))
  | .proj i, _, x, y => .eq (.var y) (.var (x i))
  | .comp (m:=m) f p, k, x, y =>
    many m k (.and
      (allOf m (fun i => graph (p i) (k+m) x (k+i.val)))
      (graph f (k+m) (fun i => k+i.val) y))
  | .recN a s, k, x, y =>
    let t := fun j => x j.succ
    tab k (x 0) y (graph a (k+3) t (k+2))
      (graph s (k+5) (cons (k+3) (cons (k+2) t)) (k+4))

theorem valCons {n : Nat} (ρ : Env) (a : Nat) (v : V n) :
    val ρ (cons a v) = cons (ρ a) (val ρ v) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem goodCons {n k a : Nat} {v : V n} (h : ok k a) (u : good k v) :
    good k (cons a v) := by
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ j => exact u j

theorem ok.more {k k' i : Nat} (u : ok k i) (h : k ≤ k') : ok k' i :=
  ⟨Nat.lt_of_lt_of_le u.1 h,u.2⟩

theorem graph_iff {n : Nat} (p : PR n) (k : Nat) (x : V n) (y : Nat)
    (hk : 11 < k) (hx : good k x) (hy : ok k y) (ρ : Env) :
    (graph p k x y).holds ρ ↔ ρ y = p.eval (val ρ x) := by
  induction p generalizing k y ρ with
  | zero => rfl
  | succ => rfl
  | proj i => rfl
  | @comp n m f p H IH =>
    rw [graph,many_iff]
    have V0 (i : Fin m) : ok (k+m) (k+i.val) := by unfold ok; omega
    have V1 (v : V m) : val (put m k v ρ) (fun i : Fin m => k+i.val) = v :=
      funext (fun i => atSlot _ _ _)
    have facts (v : V m) :
        (allOf m (fun i => graph (p i) (k+m) x (k+i.val))).holds (put m k v ρ) ↔
          ∀ i, v i = (p i).eval (val ρ x) := by
      rw [allOf_iff]
      apply forall_congr'
      intro i
      rw [IH i _ _ _ (by omega) (fun j => (hx j).more (by omega)) (V0 i),
        atSlot,valPut _ _ hx]
    have result (v : V m) :
        (graph f (k+m) (fun i => k+i.val) y).holds (put m k v ρ) ↔
          ρ y = f.eval v := by
      rw [H _ _ _ (by omega) V0 (hy.more (by omega)),before _ _ hy.1,V1]
    rw [PR.eval]
    constructor
    · rintro ⟨v,h⟩
      rw [and_holds,facts,result] at h
      exact (funext h.1) ▸ h.2
    · intro h
      exact ⟨fun i => (p i).eval (val ρ x),
        (and_holds _ _ _).mpr ⟨(facts _).mpr (fun i => rfl),(result _).mpr h⟩⟩
  | @recN n a s A S =>
    let t := fun i : Fin n => x i.succ
    have tx : good k t := fun i => hx i.succ
    rw [graph,PR.eval]
    apply tab_iff ρ hk (hx 0) hy
      (a.eval (val ρ t)) (fun i r => s.eval (cons r (cons i (val ρ t))))
    · intro b c z
      rw [A _ _ _ (by omega) (fun i => (tx i).more (by omega)) (by unfold ok; omega)]
      have target : val (((ρ.update k b).update (k+1) c).update (k+2) z) t = val ρ t := by
        funext j
        have := (tx j).1
        simp [val,Env.update,show t j ≠ k by omega, show t j ≠ k+1 by omega,
          show t j ≠ k+2 by omega]
      rw [target]
      simp only [Env.update,ite_true]
    · intro b c i r z
      have u : good (k+5) (cons (k+3) (cons (k+2) t)) :=
        goodCons (by unfold ok; omega) (goodCons (by unfold ok; omega)
          (fun j => (tx j).more (by omega)))
      rw [S _ _ _ (by omega) u (by unfold ok; omega),valCons,valCons]
      have target : val (((((ρ.update k b).update (k+1) c).update (k+2) i).update (k+3) r).update (k+4) z) t = val ρ t := by
        funext j
        have := (tx j).1
        simp [val,Env.update,show t j ≠ k by omega, show t j ≠ k+1 by omega,
          show t j ≠ k+2 by omega,show t j ≠ k+3 by omega,show t j ≠ k+4 by omega]
      rw [target]
      simp [Env.update]

def pairTest (p : PR 2) : Form :=
  .ex 12 (.and (.eq (.var 12) (.succ .zero)) (graph p 13 (cons 0 (cons 1 Fin.elim0)) 12))

theorem pairTest_iff (p : PR 2) (ρ : Env) :
    (pairTest p).holds ρ ↔ test p (ρ 0) (ρ 1) = 1 := by
  have g : good 13 (cons 0 (cons 1 Fin.elim0)) :=
    goodCons (by unfold ok; decide) (goodCons (by unfold ok; decide) (fun i => Fin.elim0 i))
  have hh (z : Nat) : val (ρ.update 12 z) (cons 0 (cons 1 Fin.elim0)) =
      cons (ρ 0) (cons (ρ 1) Fin.elim0) := by
    rw [valCons,valCons]
    exact congrArg (fun v => cons (ρ 0) (cons (ρ 1) v)) (funext (fun i => Fin.elim0 i))
  rw [pairTest,ex_holds]
  constructor
  · rintro ⟨z,h⟩
    rw [and_holds,graph_iff _ _ _ _ (by decide) g (by unfold ok; decide),hh] at h
    exact h.2.symm.trans h.1
  · intro h
    refine ⟨1,(and_holds _ _ _).mpr ⟨rfl,?_⟩⟩
    rw [graph_iff _ _ _ _ (by decide) g (by unfold ok; decide),hh]
    exact h.symm

#print axioms graph
#print axioms graph_iff
#print axioms pairTest_iff
end PALogic.Spec.PA.Pred

namespace PALogic.Spec.PA.Pred
open Aperture.Bridge TraceEncoding

theorem manyFree (m k : Nat) (f : Form) (i : Nat) (h : i ∈ (many m k f).freeVars) :
    i ∈ f.freeVars ∧ ∀ j : Fin m, i ≠ k+j.val := by
  induction m generalizing k with
  | zero => exact ⟨h,fun j => Fin.elim0 j⟩
  | succ m ih =>
    simp [many,Form.ex,Form.freeVars] at h
    obtain ⟨a,b⟩ := ih (k+1) h.1
    refine ⟨a,fun j => ?_⟩
    cases j using Fin.cases with
    | zero => simpa using h.2
    | succ j =>
      have u := b j
      simp only [Fin.val_succ]; omega

theorem allFree (m : Nat) (f : Fin m → Form) (i : Nat) (h : i ∈ (allOf m f).freeVars) :
    ∃ j, i ∈ (f j).freeVars := by
  induction m with
  | zero => simp [allOf,Form.top,Form.freeVars,Term.vars] at h
  | succ m ih =>
    simp [allOf,Form.and,Form.freeVars] at h
    rcases h with a|a
    · exact ⟨0,a⟩
    · obtain ⟨j,u⟩ := ih _ a; exact ⟨j.succ,u⟩

theorem tabFree (k x y i : Nat) (a s : Form) (h : i ∈ (tab k x y a s).freeVars) :
    i = x ∨ i = y ∨
    (i ∈ a.freeVars ∧ i ≠ k+2) ∨
    (i ∈ s.freeVars ∧ i ≠ k+2 ∧ i ≠ k+3 ∧ i ≠ k+4) := by
  simp [tab,betaForm,Form.bEx,Form.and,Form.ex,Form.freeVars,Term.num,Term.vars] at h
  grind

theorem graphFree {n : Nat} (p : PR n) (k : Nat) (x : V n) (y i : Nat)
    (h : i ∈ (graph p k x y).freeVars) : i = y ∨ ∃ j, i = x j := by
  induction p generalizing i k y with
  | zero => left; simpa [graph,Term.vars,Form.freeVars] using h
  | succ =>
    simp [graph,Term.vars,Form.freeVars] at h
    exact h.imp_right (fun e => ⟨0,e⟩)
  | proj j =>
    simp [graph,Term.vars,Form.freeVars] at h
    exact h.imp_right (fun e => ⟨j,e⟩)
  | @comp n m f p H IH =>
    rw [graph] at h
    obtain ⟨a,t⟩ := manyFree _ _ _ _ h
    simp only [Form.and,Form.freeVars,List.mem_append] at a
    rcases a with a|a
    · obtain ⟨j,hj⟩ := allFree _ _ _ a
      exact .inr ((IH j _ _ _ _ hj).resolve_left (t j))
    · rcases H _ _ _ _ a with z|⟨j,z⟩
      · exact .inl z
      exact (t j z).elim
  | @recN n a s A H =>
    rw [graph] at h
    rcases tabFree _ _ _ _ _ _ h with u|u|⟨u,v⟩|⟨u,v,w,z⟩
    · exact .inr ⟨0,u⟩
    · exact .inl u
    · obtain ⟨j,b⟩ := (A _ _ _ _ u).resolve_left v
      exact .inr ⟨j.succ,b⟩
    · obtain ⟨j,b⟩ := (H _ _ _ _ u).resolve_left z
      cases j using Fin.cases with
      | zero => exact (w b).elim
      | succ j =>
        cases j using Fin.cases with
        | zero => exact (v b).elim
        | succ j => exact .inr ⟨j.succ,b⟩

theorem pairFree (p : PR 2) {i : Nat} (h : i ∈ (pairTest p).freeVars) : i = 0 ∨ i = 1 := by
  simp [pairTest,Form.and,Form.ex,Form.freeVars,Term.vars] at h
  obtain ⟨j,w⟩ := (graphFree _ _ _ _ _ h.1).resolve_left h.2
  cases j using Fin.cases with
  | zero => exact .inl w
  | succ j =>
    cases j using Fin.cases with
    | zero => exact .inr w
    | succ j => exact Fin.elim0 j

#print axioms pairFree
end PALogic.Spec.PA.Pred
