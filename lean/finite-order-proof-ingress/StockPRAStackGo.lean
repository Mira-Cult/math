import StockPRAStackScore

/-! Numerical structural call progress for the actual StockSponsorStack.go
opcode in every PRA model, with the real one/two-child schedule. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockStackGo
open Bridge Code
open StockIndexedUnifiedPRArithmetic (field)
open StockStackScore (work withOne withTwo single score scorePR jPR node1_model node2_model
  score_exact score_job score_least forkMass forkMassTail)
open StockWordFields (field_model match_model push_model const_model tail_model)
open StockPairRaw (head_zero tail_zero mass_strict)
open StockBoundedFold (out out_cons)
open StockWorkWeight (job afterBind key_nonzero direct_budget fork_budget unary_budget binding_budget)
variable {M : Type} [Ops M] [Model M]

attribute [local instance] Classical.propDecidable
abbrev f (w : M) (i : Nat) := StockWordFields.nth w i
abbrev Q (r : M) := out scorePR r

theorem lit_inj {i j : Nat} : (lit i : M) = lit j → i = j := by
  induction i generalizing j with
  | zero =>
    cases j
    · intro _; rfl
    · intro h; exact False.elim (Equations.nz _ h.symm)
  | succ i ih =>
    cases j
    · intro h; exact False.elim (Equations.nz _ h)
    · intro h; exact congrArg Nat.succ (ih (Equations.inj _ _ h))

theorem lit_eq {i j : Nat} : (lit i : M) = lit j ↔ i = j :=
  ⟨lit_inj,congrArg lit⟩

theorem asmOne (tag : Nat) (x : M) (valid : tag=2 ∨ tag=3 ∨ tag=5) :
    score (withOne tag x) = O := by
  rcases valid with rfl|rfl|rfl <;>
    simp [score,withOne,StockWordFields.nth,StockWordFields.tailN,headCons,lit_eq]

theorem asmEmpty (tag : Nat) (valid : tag=1 ∨ tag=4 ∨ tag=6) :
    score (single tag : M) = O := by
  rcases valid with rfl|rfl|rfl <;>
    simp [score,single,StockWordFields.nth,StockWordFields.tailN,headCons,lit_eq]

theorem bindScore (p g : M) : score (withTwo 7 p g) = afterBind p := by
  simp [score,withTwo,StockWordFields.nth,StockWordFields.tailN,headCons,tailCons,lit_eq]

omit [Model M] in
theorem tailN_succ (i : Nat) (w : M) :
    StockWordFields.tailN i (tail w) = StockWordFields.tailN (i+1) w := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [StockWordFields.tailN,ih]

theorem field_fit (i : Nat) (w : M) : f w i ≤ₚ StockPairRaw.mass (i+1) w := by
  induction i generalizing w with
  | zero =>
    change head w ≤ₚ head w ⊕ₚ Z
    rw [addZ]
    exact leR _
  | succ i ih =>
    change head (StockWordFields.tailN (i+1) w) ≤ₚ head w ⊕ₚ StockPairRaw.mass (i+1) (tail w)
    rw [← tailN_succ]
    exact leTrans (ih (tail w)) (leParts' _ _)

theorem directGap (i : Nat) (w : M) (h : f w 0 ≠ Z) : S (f w i) ≤ₚ w := by
  have wn : w ≠ Z := fun e => h (e ▸ head_zero)
  exact leTrans (leSucc (field_fit i w)) (mass_strict (i+1) w wn)

theorem out_job (x g r : M) : Q (consN (work x g) r) = job x ⊕ₚ Q r := by
  unfold Q
  rw [out_cons scorePR,score_exact,score_job]

theorem out_emptyAsm (i : Nat) (r : M) (h : i=1 ∨ i=4 ∨ i=6) :
    Q (consN (single i) r) = O ⊕ₚ Q r := by
  unfold Q
  rw [out_cons scorePR,score_exact,asmEmpty _ h]

theorem out_oneAsm (i : Nat) (x r : M) (h : i=2 ∨ i=3 ∨ i=5) :
    Q (consN (withOne i x) r) = O ⊕ₚ Q r := by
  unfold Q
  rw [out_cons scorePR,score_exact,asmOne _ _ h]

theorem out_binding (p g r : M) :
    Q (consN (withTwo 7 p g) r) = afterBind p ⊕ₚ Q r := by
  unfold Q
  rw [out_cons scorePR,score_exact,bindScore]

theorem price_add {a b : M} (h : S a ≤ₚ b) (c : M) :
    S (a ⊕ₚ c) ≤ₚ b ⊕ₚ c := by
  rw [← addSucc]
  exact leAddRight h c

theorem immediate_cost (x r : M) : S (Q r) ≤ₚ job x ⊕ₚ Q r := by
  have e : O ⊕ₚ Q r = S (Q r) := by rw [O,addSucc,addZero]
  rw [← e]
  exact leAddRight (StockWorkWeight.weight_positive x) _

abbrev n0 (w : M) := f w 0
abbrev n1 (w : M) := f w 1
abbrev n2 (w : M) := f w 2
abbrev n3 (w : M) := f w 3

def args4 (x g r d : M) : Fin 4 → M :=
  push x (push g (push r (push d Fin.elim0)))

def GoWork (x g r d : M) :=
  F (eval (StockSponsor.Number.go (.proj 0) (.proj 1) (.proj 2) (.proj 3)) (args4 x g r d))

noncomputable def goHead (x g r env : M) : M :=
  let ab := consN (n1 (n0 g)) (consN (n2 (n0 g)) (tail g))
  if n0 x = lit 0 then r
  else if n0 x = lit 1 then r
  else if n0 x = lit 2 then consN (work (n1 x) g) (consN (work (n2 x) g) (consN (single 1) r))
  else if n0 x = lit 3 then r
  else if n0 x = lit 4 then consN (work (n2 x) g) (consN (withOne 2 (n1 x)) r)
  else if n0 x = lit 5 then consN (work (n2 x) g) (consN (work (n3 x) g) (consN (withOne 3 (n1 x)) r))
  else if n0 x = lit 6 then r
  else if n0 x = lit 7 then consN (work (n1 x) g) (consN (single 4) r)
  else if n0 x = lit 8 then consN (work (n2 x) g) (consN (work (n3 x) g) (consN (withOne 5 (n1 x)) r))
  else if n0 x = lit 9 then consN (work (n1 x) g) (consN (work (n2 x) g) (consN (single 6) r))
  else if n0 x = lit 10 then consN (work (n1 x) g) (consN (withTwo 7 (n2 x) g) r)
  else if n0 x = lit 11 then consN (work (n2 x) env) r
  else if n0 (n0 g) = lit 1 then consN (work (n1 x) ab) r else r

omit [Model M] in
theorem f_ite (P : Prop) [Decidable P] (x y : M) :
    F (if P then x else y) = if P then F x else F y := by
  by_cases q : P <;> simp only [q, ite_true, ite_false]

theorem unary_model {k : Nat} (i : Nat) (p : PR k) (g : Fin k → M) :
    eval (StockIndexedUnifiedPRArithmetic.unary i p) g = withOne i (eval p g) :=
  node1_model i p g

theorem go_work_any {k : Nat} (x g r d : PR k) (a : Fin k → M) :
    F (eval (StockSponsor.Number.go x g r d) a) =
      goHead (eval x a) (eval g a) (eval r a)
        (eval (StockSponsor.Number.selectRows (field x 1) g) a) := by
  unfold goHead StockSponsor.Number.go
  simp only [match_model,pairE,push_model,node2_model,unary_model,const_model,field_model,tail_model,
    oneE,Equations.zero,f_ite,fstPair]
  rfl

theorem go_head_decreases (x g r env : M) : S (Q (goHead x g r env)) ≤ₚ job x ⊕ₚ Q r := by
  unfold goHead
  by_cases h0 : n0 x = lit 0
  · rw [ite_eq_left h0]
    exact immediate_cost _ _
  rw [ite_eq_right h0]
  by_cases h1 : n0 x = lit 1
  · rw [ite_eq_left h1]
    exact immediate_cost _ _
  rw [ite_eq_right h1]
  by_cases h2 : n0 x = lit 2
  · rw [ite_eq_left h2]
    rw [out_job,out_job,out_emptyAsm 1 r (.inl rfl)]
    simpa only [addAssoc] using price_add (fork_budget (forkMass x 0 h2)) (Q r)
  rw [ite_eq_right h2]
  by_cases h3 : n0 x = lit 3
  · rw [ite_eq_left h3]
    exact immediate_cost _ _
  rw [ite_eq_right h3]
  by_cases h4 : n0 x = lit 4
  · rw [ite_eq_left h4]
    rw [out_job,out_oneAsm 2 _ _ (.inl rfl)]
    have fit := forkMass x 2 h4
    have le := leSucc (leSucc (leParts' (n1 x) (n2 x)))
    simpa only [addAssoc] using price_add (unary_budget (leTrans le fit)) (Q r)
  rw [ite_eq_right h4]
  by_cases h5 : n0 x = lit 5
  · rw [ite_eq_left h5]
    rw [out_job,out_job,out_oneAsm 3 _ _ (.inr (.inl rfl))]
    simpa only [addAssoc] using price_add (fork_budget (forkMassTail x 3 h5)) (Q r)
  rw [ite_eq_right h5]
  by_cases h6 : n0 x = lit 6
  · rw [ite_eq_left h6]
    exact immediate_cost _ _
  rw [ite_eq_right h6]
  by_cases h7 : n0 x = lit 7
  · rw [ite_eq_left h7]
    rw [out_job,out_emptyAsm 4 r (.inr (.inl rfl))]
    have fit := forkMass x 5 h7
    have le := leSucc (leSucc (leParts (n1 x) (n2 x)))
    simpa only [addAssoc] using price_add (unary_budget (leTrans le fit)) (Q r)
  rw [ite_eq_right h7]
  by_cases h8 : n0 x = lit 8
  · rw [ite_eq_left h8]
    rw [out_job,out_job,out_oneAsm 5 _ _ (.inr (.inr rfl))]
    simpa only [addAssoc] using price_add (fork_budget (forkMassTail x 6 h8)) (Q r)
  rw [ite_eq_right h8]
  by_cases h9 : n0 x = lit 9
  · rw [ite_eq_left h9]
    rw [out_job,out_job,out_emptyAsm 6 r (.inr (.inr rfl))]
    simpa only [addAssoc] using price_add (fork_budget (forkMass x 7 h9)) (Q r)
  rw [ite_eq_right h9]
  by_cases h10 : n0 x = lit 10
  · rw [ite_eq_left h10]
    rw [out_job,out_binding]
    simpa only [addAssoc] using price_add (binding_budget (forkMass x 8 h10)) (Q r)
  rw [ite_eq_right h10]
  by_cases h11 : n0 x = lit 11
  · rw [ite_eq_left h11]
    rw [out_job]
    exact price_add (direct_budget (directGap 2 x h0)) (Q r)
  rw [ite_eq_right h11]
  by_cases h12 : n0 (n0 g) = lit 1
  · rw [ite_eq_left h12]
    rw [out_job]
    exact price_add (direct_budget (directGap 1 x h0)) _
  rw [ite_eq_right h12]
  exact immediate_cost _ _

theorem go_decreases_any {k : Nat} (x g r d : PR k) (a : Fin k → M) :
    S (Q (F (eval (StockSponsor.Number.go x g r d) a))) ≤ₚ job (eval x a) ⊕ₚ Q (eval r a) := by
  rw [go_work_any]
  exact go_head_decreases _ _ _ _

theorem go_decreases (x g r d : M) : S (Q (GoWork x g r d)) ≤ₚ job x ⊕ₚ Q r := by
  unfold GoWork
  have v0 : args4 x g r d 0 = x := rfl
  have v2 : args4 x g r d 2 = r := rfl
  simpa only [Equations.proj,v0,v2] using
    (go_decreases_any (.proj 0) (.proj 1) (.proj 2) (.proj 3) (args4 x g r d))

#print axioms go_decreases
end Aperture.PRA.StockStackGo
