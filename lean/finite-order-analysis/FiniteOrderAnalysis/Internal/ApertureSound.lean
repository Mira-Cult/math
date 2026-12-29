import FiniteOrderAnalysis.Internal.ApertureSchemas

namespace Aperture.Model
open Z3Source

def side (P : Fm → Prop) (l : List Fm) := ∀ x ∈ l, P x
def Valid (q : Seq) := ∀ ρ, side (holds ρ) q.ant → side (fun x => ¬holds ρ x) q.suc → False

theorem add {P : Fm → Prop} {a l} : side P (a::l) ↔ P a ∧ side P l := by
  simp [side]

theorem insert {P : Fm → Prop} {x k l l'} (h : insertAt? k x l = some l') :
    side P l' ↔ side P (x::l) := by
  induction k generalizing l l' with
  | zero => simp [insertAt?] at h; subst_vars; rfl
  | succ k ih =>
    cases l with
    | nil => contradiction
    | cons y l =>
      simp [insertAt?] at h
      obtain ⟨zs,e,rfl⟩ := h
      rw [add,ih e,add,add,add]
      exact and_left_comm

theorem liftedSide (ρ : Env) (s x) (l : List Fm) :
    side (holds (bind ρ s x)) (l.map (Fm.lift s 0)) ↔ side (holds ρ) l := by
  simp [side,bind,lift]

theorem liftedNeg (ρ : Env) (s x) (l : List Fm) :
    side (fun b => ¬holds (bind ρ s x) b) (l.map (Fm.lift s 0)) ↔
      side (fun b => ¬holds ρ b) l := by
  simp [side,bind,lift]

theorem sound {p : Pf} {ctx : Ctx} {q : Seq} (h : infer ctx p = some q) : Valid q := by
  induction p generalizing ctx q with
  | unfocusL ih =>
    rw [infer] at h
    repeat' first | contradiction | split at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l,eq,rfl⟩ := h
    intro ρ ant suc
    have := (insert eq).mp ant
    grind only [Valid]
  | unfocusR ih =>
    rw [infer] at h
    repeat' first | contradiction | split at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l,eq,rfl⟩ := h
    intro ρ ant suc
    have := (insert eq).mp suc
    grind only [Valid]
  | comp s a =>
    rw [infer] at h
    split at h <;> try contradiction
    cases h; intro ρ ant suc
    exact ((add.mp suc).1) (comp ρ s a)
  | ext s =>
    rw [infer] at h
    split at h <;> try contradiction
    cases h; intro ρ ant suc
    exact ((add.mp suc).1) (extensional ρ s)
  | ind a =>
    rw [infer] at h
    split at h <;> try contradiction
    cases h; intro ρ ant suc
    exact ((add.mp suc).1) (inductionRule ρ a)
  | pa ax =>
    rw [infer] at h
    split at h <;> try contradiction
    cases h; intro ρ ant suc
    exact ((add.mp suc).1) (pa ρ ax)
  | eqSubst s t u phi =>
    rw [infer] at h
    split at h <;> try contradiction
    rename_i check
    simp only [Bool.and_eq_true,Tm.has,decide_eq_true_eq] at check
    cases h
    intro ρ ant suc
    have same : term ρ s t = term ρ s u := (add.mp ant).1
    have inst := (add.mp (add.mp ant).2).1
    apply (add.mp suc).1
    rw [substFm ρ s 0 _ u check.1.2.2,← same]
    exact (substFm ρ s 0 _ t check.1.1.2.2).mp inst
  | allL s a w p ih | exR s a w p ih =>
    rw [infer] at h
    split at h <;> try contradiction
    rename_i check
    have hw : w.ty = s := by simp [Tm.has] at check; exact check.2.2
    repeat' first | contradiction | split at h
    cases h
    intro ρ ant suc
    have inst : holds ρ (Fm.subst s 0 w a) ↔ holds (bind ρ s (term ρ s w)) a :=
      substFm ρ s 0 _ w hw
    have l : holds ρ (.all s a) → holds ρ (Fm.subst s 0 w a) := fun z => inst.mpr (z _)
    have r : holds ρ (Fm.subst s 0 w a) → holds ρ (.ex s a) := fun z => ⟨_,inst.mp z⟩
    grind only [Valid, = add]
  | allR s a side p ih | exL s a side p ih =>
    rw [infer] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    rename_i prev heq hq
    subst prev
    cases h
    intro ρ ant suc
    have child (x : D s) := ih heq (bind ρ s x)
    simp only [Seq.lift,add,liftedSide,liftedNeg] at child
    simp only [add,holds] at ant suc
    grind
  | _ =>
    rw [infer] at h
    repeat' first | contradiction | split at h
    all_goals cases h; intro ρ ant suc; grind only [Valid, = add, = holds]

theorem singleton {ctx : Ctx} {p a} (h : infer ctx p = some ⟨[],[a]⟩)
    (ρ : Env) : holds ρ a := by
  apply Classical.byContradiction
  intro bad
  exact sound h ρ (by simp [side]) (by simp [side,bad])

#print axioms sound
#print axioms singleton
end Aperture.Model
