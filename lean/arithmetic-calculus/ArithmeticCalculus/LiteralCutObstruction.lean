import ArithmeticCalculus.Derivation
/-! The literal original Stock sequent grammar does not enjoy cut-free
completeness with its nonlogical axiom leaves. This is not an
obstruction to analytic reformulations or the guarded target grammar. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Z3Source.LiteralCutObstruction

def atom : Fm := .eqN (.add .zero .zero) .zero

def cutFree : Pf → Bool
  | .cut .. => false
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p
  | .unfocusL _ p | .unfocusR _ p | .negL p | .negR p
  | .impR p | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p
  | .allL _ _ _ p | .allR _ _ _ p | .exR _ _ _ p | .exL _ _ _ p => cutFree p
  | .impL p q | .andR p q | .orL p q => cutFree p && cutFree q
  | .id _ | .botL | .comp .. | .ext _ | .ind _ | .eqRefl .. | .eqSubst .. | .pa _ => true

/-- Actual syntactic cut count, with every original constructor covered. -/
def cutCount : Pf → Nat
  | .cut _ p q => cutCount p + cutCount q + 1
  | .wkL _ p | .wkR _ p | .ctrL p | .ctrR p
  | .unfocusL _ p | .unfocusR _ p | .negL p | .negR p
  | .impR p | .andL1 _ p | .andL2 _ p | .orR1 _ p | .orR2 _ p
  | .allL _ _ _ p | .allR _ _ _ p | .exR _ _ _ p | .exL _ _ _ p => cutCount p
  | .impL p q | .andR p q | .orL p q => cutCount p + cutCount q
  | .id _ | .botL | .comp .. | .ext _ | .ind _ | .eqRefl .. | .eqSubst .. | .pa _ => 0

theorem countZero (p : Pf) : cutCount p = 0 ↔ cutFree p = true := by
  induction p <;> simp_all [cutCount,cutFree]

/-- Closed antecedent, only copies of the selected atomic formula on
the right. Includes the empty right roster to admit inverse weakening. -/
def narrow (q : Seq) : Prop := q.ant = [] ∧ ∀ f ∈ q.suc, f = atom

private theorem inserted {α : Type} {a : α} {xs ys : List α} {k : Nat}
    (h : insertAt? k a xs = some ys) :
    a ∈ ys ∧ ∀ x ∈ xs, x ∈ ys := by
  induction k generalizing xs ys with
  | zero =>
    simp [insertAt?] at h
    subst ys
    exact ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
  | succ k ih =>
    cases xs with
    | nil => simp [insertAt?] at h
    | cons x xs =>
      simp only [insertAt?,Option.map_eq_some_iff] at h
      obtain ⟨zs,e,rfl⟩ := h
      obtain ⟨ha,hxs⟩ := ih e
      refine ⟨List.mem_cons_of_mem _ ha,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hxs y hy)

/-- Every literal cut-free proof fails to derive any narrow sequent.
The only possible right structural steps preserve this property. -/
theorem noNarrow (p : Pf) {c : Ctx} {q : Seq}
    (cf : cutFree p = true) (h : infer c p = some q) (n : narrow q) : False := by
  induction p generalizing c q <;> simp only [cutFree] at cf <;> simp only [infer] at h
  case wkR a p ih =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i r hr
    cases h
    exact ih cf hr ⟨n.1,fun f hf => n.2 f (List.mem_cons_of_mem _ hf)⟩
  case ctrR p ih =>
    split at h <;> try contradiction
    rename_i r hr
    split at h <;> try contradiction
    rename_i a b rest e
    split at h <;> try contradiction
    rename_i eq
    cases h
    have ab : a = b := eq
    refine ih cf hr ⟨n.1,?_⟩
    intro f hf
    rw [e] at hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact n.2 _ List.mem_cons_self
    · rcases List.mem_cons.mp hf with rfl|hf
      · rw [←ab]; exact n.2 _ List.mem_cons_self
      · exact n.2 _ (List.mem_cons_of_mem _ hf)
  case unfocusL j p ih =>
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i a r e
    obtain ⟨zs,he,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ha,_⟩ := inserted he
    rw [←eq] at n
    have z : zs = [] := n.1
    rw [z] at ha
    contradiction
  case unfocusR j p ih =>
    split at h <;> try contradiction
    rename_i r hr
    split at h <;> try contradiction
    rename_i a rest e
    obtain ⟨zs,he,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ha,hRest⟩ := inserted he
    rw [←eq] at n
    refine ih cf hr ⟨n.1,?_⟩
    intro f hf
    rw [e] at hf
    rcases List.mem_cons.mp hf with rfl|hf
    · exact n.2 _ ha
    · exact n.2 _ (hRest _ hf)
  case pa ax =>
    cases ax <;> split at h <;> try contradiction
    all_goals cases h; simp_all [narrow,atom,PAAxiom.formula,Fm.eqN]
  all_goals
    repeat' first | contradiction | split at h
    all_goals cases h; simp_all [narrow,atom,Fm.eqN,compFormula,extFormula,indFormula]
    all_goals rcases n with ⟨_,a,b⟩; cases a.symm.trans b

def axiomBody : Fm := .eqN (.add (.var 0) .zero) (.var 0)

def acceptedProof : Pf :=
  .cut (.all .nat axiomBody)
    (.unfocusR 1 (.wkR atom (.pa .addZero)))
    (.allL .nat axiomBody (.num .zero) (.id atom))

theorem accepted : infer Ctx.z2 acceptedProof = some ⟨[],[atom]⟩ := by decide

theorem noCutFreeProof (p : Pf) :
    infer Ctx.z2 p = some ⟨[],[atom]⟩ → cutFree p = false := by
  intro h
  cases e : cutFree p with
  | false => rfl
  | true => exact (noNarrow p e h ⟨rfl,by simp⟩).elim

theorem impossibleOriginalCutFreeNormalization :
    ¬ ∀ p, infer Ctx.z2 p = some ⟨[],[atom]⟩ →
      ∃ q, infer Ctx.z2 q = some ⟨[],[atom]⟩ ∧ cutFree q = true := by
  intro h
  obtain ⟨q,eq,c⟩ := h acceptedProof accepted
  rw [noCutFreeProof q eq] at c
  contradiction

theorem acceptedProofOneCut : cutCount acceptedProof = 1 := rfl

/-- The displayed accepted proof has one cut and that is minimal.
No same-judgment accepted edit, even a non-local one, can make its
literal source cut count strictly smaller. -/
theorem noStrictCutDecrease (q : Pf)
    (h : infer Ctx.z2 q = some ⟨[],[atom]⟩) :
    ¬ cutCount q < cutCount acceptedProof := by
  intro bad
  rw [acceptedProofOneCut] at bad
  have z : cutCount q = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bad)
  have cf := (countZero q).mp z
  rw [noCutFreeProof q h] at cf
  contradiction

#print axioms countZero
#print axioms noStrictCutDecrease
#print axioms accepted
#print axioms noNarrow
#print axioms noCutFreeProof
#print axioms impossibleOriginalCutFreeNormalization
end Z3Source.LiteralCutObstruction
