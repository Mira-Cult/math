import PAAnalysis.ProofTheory.Bounding
import PALogic.FormulaSemantics

/-! Finite verification of truth of the exact PA reflection fragment,
including arbitrary nested bounded universal quantifiers. One global
bound witnesses every existential branch in a finite true evaluation. -/
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.SigmaWitness
open BeeperPA.CutElim PALogic.PATrace

inductive Body where
  | eq (t u : Term)
  | lt (t u : Term)
  | negEq (t u : Term)
  | negLt (t u : Term)
  | and (p q : Body)
  | or (p q : Body)
  | ex (x : Nat) (p : Body)
  | bAll (x : Nat) (bound : Term) (p : Body) (fresh : x ∉ bound.vars)

def Body.form : Body → Form
  | .eq t u => .eq t u
  | .lt t u => .lt t u
  | .negEq t u => .neg (.eq t u)
  | .negLt t u => .neg (.lt t u)
  | .and p q => .and p.form q.form
  | .or p q => .or p.form q.form
  | .ex x p => .ex x p.form
  | .bAll x bound p _ => .bAll x bound p.form

theorem Body.sigma (p : Body) : Sigma1Form p.form := by
  induction p with
  | eq => exact .eq _ _
  | lt => exact .lt _ _
  | negEq => exact .negEq _ _
  | negLt => exact .negLt _ _
  | and p q ih jh => exact .and ih jh
  | or p q ih jh => exact .or ih jh
  | ex x p ih => exact .ex x ih
  | bAll x b p h ih => exact .bAll x b h ih

theorem sigmaExact (p : Form) : Sigma1Form p ↔ ∃ b : Body, b.form=p := by
  constructor
  · intro h
    induction h with
    | eq t u => exact ⟨.eq t u,rfl⟩
    | lt t u => exact ⟨.lt t u,rfl⟩
    | negEq t u => exact ⟨.negEq t u,rfl⟩
    | negLt t u => exact ⟨.negLt t u,rfl⟩
    | and _ _ hp hq => obtain ⟨a,rfl⟩ := hp; obtain ⟨b,rfl⟩ := hq; exact ⟨.and a b,rfl⟩
    | or _ _ hp hq => obtain ⟨a,rfl⟩ := hp; obtain ⟨b,rfl⟩ := hq; exact ⟨.or a b,rfl⟩
    | ex x _ hp => obtain ⟨a,rfl⟩ := hp; exact ⟨.ex x a,rfl⟩
    | bAll x bound h _ hp => obtain ⟨a,rfl⟩ := hp; exact ⟨.bAll x bound a h,rfl⟩
  · rintro ⟨b,rfl⟩; exact b.sigma

def verify : Body → Env → Nat → Bool
  | .eq t u, e, _ => decide (t.eval e=u.eval e)
  | .lt t u, e, _ => decide (t.eval e<u.eval e)
  | .negEq t u, e, _ => decide (t.eval e≠u.eval e)
  | .negLt t u, e, _ => decide (¬ t.eval e<u.eval e)
  | .and p q, e, w => verify p e w && verify q e w
  | .or p q, e, w => verify p e w || verify q e w
  | .ex x p, e, w => (List.range (w+1)).any (fun v => verify p (e.update x v) w)
  | .bAll x bound p _, e, w => (List.range (bound.eval e)).all (fun v => verify p (e.update x v) w)

theorem mono (p : Body) (e : Env) {w z : Nat} (h : w≤z) : verify p e w=true → verify p e z=true := by
  induction p generalizing e with
  | eq | lt | negEq | negLt => exact id
  | and p q ih jh => simp only [verify,Bool.and_eq_true]; exact fun a => ⟨ih _ a.1,jh _ a.2⟩
  | or p q ih jh => simp only [verify,Bool.or_eq_true]; exact fun a => a.imp (ih _) (jh _)
  | ex x p ih =>
    simp only [verify,List.any_eq_true,List.mem_range]
    rintro ⟨v,hv,ha⟩
    exact ⟨v,by omega,ih _ ha⟩
  | bAll x b p hb ih =>
    simp only [verify,List.all_eq_true,List.mem_range]
    exact fun a v hv => ih _ (a v hv)

theorem sound (p : Body) (e : Env) (w : Nat) : verify p e w=true → p.form.holds e := by
  induction p generalizing e with
  | eq | lt | negEq | negLt => simp [verify,Body.form,Form.holds]
  | and p q ih jh => simp only [verify,Bool.and_eq_true,Body.form,and_holds]; exact fun h=>⟨ih _ h.1,jh _ h.2⟩
  | or p q ih jh => simp only [verify,Bool.or_eq_true,Body.form,or_holds]; exact fun h=>h.imp (ih _) (jh _)
  | ex x p ih =>
    simp only [verify,List.any_eq_true,List.mem_range,Body.form,ex_holds]
    rintro ⟨v,hv,h⟩; exact ⟨v,ih _ h⟩
  | bAll x b p hb ih =>
    simp only [verify,List.all_eq_true,List.mem_range,Body.form,bAll_holds _ _ _ _ hb]
    exact fun h v hv => ih _ (h v hv)

/-- This finite choice is only a mathematical existence proof for the
common witness bound, not an unbounded search inside the verifier. -/
private theorem finiteBound (N : Nat) (R : Nat → Nat → Prop)
    (mon : ∀ v a b, a≤b → R v a → R v b)
    (h : ∀ v<N, ∃ w, R v w) : ∃ w, ∀ v<N, R v w := by
  induction N with
  | zero => exact ⟨0,fun v hv => False.elim (Nat.not_lt_zero v hv)⟩
  | succ N ih =>
    obtain ⟨a,ha⟩ := ih (fun v hv => h v (Nat.lt_succ_of_lt hv))
    obtain ⟨b,hb⟩ := h N (Nat.lt_succ_self _)
    refine ⟨max a b,fun v hv => ?_⟩
    by_cases e : v=N
    · subst v; exact mon _ _ _ (Nat.le_max_right _ _) hb
    · exact mon _ _ _ (Nat.le_max_left _ _) (ha v (by omega))

theorem complete (p : Body) (e : Env) : p.form.holds e → ∃ w, verify p e w=true := by
  induction p generalizing e with
  | eq | lt | negEq | negLt => intro h; exact ⟨0,by simpa [verify,Body.form,Form.holds] using h⟩
  | and p q ih jh =>
    intro h
    obtain ⟨a,b⟩ := (and_holds _ _ _).mp h
    obtain ⟨u,hu⟩ := ih _ a
    obtain ⟨v,hv⟩ := jh _ b
    refine ⟨max u v,?_⟩
    simp only [verify,Bool.and_eq_true]
    exact ⟨mono _ _ (Nat.le_max_left _ _) hu,mono _ _ (Nat.le_max_right _ _) hv⟩
  | or p q ih jh =>
    intro h
    rcases (or_holds _ _ _).mp h with a|b
    · obtain ⟨u,hu⟩ := ih _ a
      refine ⟨u,?_⟩
      simp only [verify,Bool.or_eq_true]
      exact .inl hu
    · obtain ⟨v,hv⟩ := jh _ b
      refine ⟨v,?_⟩
      simp only [verify,Bool.or_eq_true]
      exact .inr hv
  | ex x p ih =>
    intro h
    obtain ⟨v,hv⟩ := (ex_holds _ _ _).mp h
    obtain ⟨u,hu⟩ := ih _ hv
    refine ⟨max u v,List.any_eq_true.mpr ⟨v,List.mem_range.mpr (by omega),?_⟩⟩
    exact mono _ _ (Nat.le_max_left _ _) hu
  | bAll x b p hb ih =>
    intro h
    have a := (bAll_holds _ _ _ _ hb).mp h
    obtain ⟨w,hw⟩ := finiteBound (b.eval e) (fun v w => verify p (e.update x v) w=true)
      (fun v _ _ he => mono p (e.update x v) he) (fun v hv => ih _ (a v hv))
    exact ⟨w,List.all_eq_true.mpr (fun v hv => hw v (List.mem_range.mp hv))⟩

theorem truthExact (p : Body) (e : Env) : p.form.holds e ↔ ∃ w, verify p e w=true :=
  ⟨complete _ _, fun ⟨w,h⟩ => sound _ _ w h⟩

#print axioms sigmaExact
#print axioms truthExact
end PALogic.Spec.PA.SigmaWitness
