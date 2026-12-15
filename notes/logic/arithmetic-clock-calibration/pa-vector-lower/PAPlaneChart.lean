import PAGuard

/-! Replace just the old-axis arithmetic formula. Free-number support and
capture avoidance are syntactic hypotheses. The truth hypothesis refers
to standard natural numbers only, never to unbounded model assignments. -/
set_option autoImplicit false
namespace PALogic.Spec.PA.Unary.Fib
open Aperture.Bridge PALogic.PATrace
namespace Code

variable (r : PR 2) (e : PA.Form) (f : ∀ i ∈ e.freeVars, i=64 ∨ i=65)
  (c : ∀ n t, (∀ i ∈ t.vars, i < 64) → PA.SafeSubst n t e)

def adapter : Ports where
  rel j := match j with
    | .axis => e
    | _ => (chart r false).rel j
  ordinary := false
  fresh n l j a := by
    cases j
    · have := f n a; omega
    · exact (chart r false).fresh n l .before a
    · exact (chart r false).fresh n l .cone a
    · exact (chart r false).fresh n l .coeff a
  clean n t h j := by
    cases j
    · exact c n t h
    · exact (chart r false).clean n t h .before
    · exact (chart r false).clean n t h .cone
    · exact (chart r false).clean n t h .coeff

theorem adapterFree (j : Pin) (i : Nat) (v : i ∈ ((adapter r e f c).rel j).freeVars) :
    i = 64 ∨ i = 65 ∨ i = 66 := by
  cases j
  · exact (f i v).imp_right Or.inl
  · exact chart_free (r:=r) (o:=false) (j:=.before) v
  · exact chart_free (r:=r) (o:=false) (j:=.cone) v
  · exact chart_free (r:=r) (o:=false) (j:=.coeff) v

private theorem replPin {u v w i} (j : Pin)
    (h : i ∈ (base (adapter r e f c) j u v w).freeVars) :
    i ∈ u.vars ∨ i ∈ v.vars ∨ i ∈ w.vars := by
  unfold base at h
  split at h
  · simp only [PA.Form.freeVars,List.mem_append] at h
    exact h.imp_right Or.inl
  simp [Port,PA.Form.ex,PA.Form.and,PA.Form.freeVars,Term.vars] at h
  by_cases a : i ∈ ((adapter r e f c).rel j).freeVars
  · have := adapterFree r e f c j i a; grind
  grind

private theorem replUses {i} (p : F)
    (h : i ∈ (forget (p.read (adapter r e f c))).freeVars) : p.uses i = true := by
  induction p with
  | pin j t u v =>
    simp only [F.read,forget_lift] at h
    simpa [F.uses,or_assoc] using replPin r e f c j h
  | probe | eq | lt =>
    simp [F.read,forget,PA.Form.freeVars,Term.vars] at h
    simp [F.uses,h]
  | arr p q a b =>
    simp only [F.read,forget,PA.Form.freeVars,List.mem_append] at h
    simpa only [F.uses,Bool.or_eq_true] using h.imp a b
  | no p a => exact a h
  | all x p a =>
    simp [F.read,forget,PA.Form.freeVars] at h
    simp [F.uses,Ne.symm h.2]; exact a (by simpa using h.1)

theorem adapterClosed (i : Nat)
    (h : i ∈ (edge (adapter r e f c)).freeVars) : i=0 ∨ i=1 := by
  have v := replUses r e f c (Edge (V 0) (V 1)) h
  by_cases u : i < 10
  · have aux : ∀ k : Fin 10, (Edge (V 0) (V 1)).uses k.val = true → k.val = 0 ∨ k.val = 1 := by decide
    exact aux ⟨i,u⟩ v
  · have b (j : Nat) (h : j≤9) : i ≠ j := by omega
    simp [Edge,Good,Top,Policy,Branch,Child,Nest,Bottom,Lower,C,B,Axis,R,
      F.some,F.yes,F.either,F.uses,V,Term.vars,
      b 0 (by decide),b 1 (by decide),
      b 2 (by decide),b 3 (by decide),b 5 (by decide),b 6 (by decide),
      b 7 (by decide),b 8 (by decide),b 9 (by decide)] at v


theorem adapterRel (h : ∀ ρ, e.holds ρ ↔ Old r (ρ 64) (ρ 65)) (j : Pin) (ρ : Env) :
    ((adapter r e f c).rel j).holds ρ ↔ ((chart r false).rel j).holds ρ := by
  cases j
  · change e.holds ρ ↔ (shift (eval3 (table r))).holds ρ
    rw [h,shift_ok,eval3_ok,evalTable]
    rfl
  all_goals rfl

theorem adapterRead (h : ∀ ρ, e.holds ρ ↔ Old r (ρ 64) (ρ 65)) (p : F) (ρ : Env) :
    (forget (p.read (adapter r e f c))).holds ρ ↔ (forget (p.read (chart r false))).holds ρ := by
  induction p generalizing ρ with
  | pin j t u v =>
    simp only [F.read,forget_lift]
    have a : (adapter r e f c).ordinary = false := rfl
    have b : (chart r false).ordinary = false := rfl
    simp only [base,a,b,Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    simp only [Port,ex_holds,and_holds,adapterRel r e f c h j]
  | arr p q a b => exact imp_congr (a ρ) (b ρ)
  | no p a => exact not_congr (a ρ)
  | all i p a => exact forall_congr' (fun n => a (ρ.update i n))
  | _ => rfl

theorem adapterTruth (u : Linear r)
    (h : ∀ ρ, e.holds ρ ↔ Old r (ρ 64) (ρ 65)) (ρ : Env) :
    (edge (adapter r e f c)).holds ρ ↔ test (liftOrder r) (ρ 0) (ρ 1) ≠ 0 :=
  (adapterRead r e f c h (Edge (V 0) (V 1)) ρ).trans
    ((exactEdge u false (fun h => Bool.noConfusion h) ρ).trans (comparison ..).symm)

#print axioms adapterClosed
#print axioms adapterRead
#print axioms adapterTruth
end Code
end PALogic.Spec.PA.Unary.Fib
