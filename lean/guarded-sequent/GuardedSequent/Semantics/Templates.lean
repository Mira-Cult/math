import GuardedSequent.Semantics.Values
/-! Scoped templates and their realizations in the cut-free phase space. -/
namespace RichGentzen
open Z3Source

def E.up (d : Nat) : E → E
  | .slot j => if j < d then .slot j else .slot (j+1)
  | .p s n => .p s n
  | .zero => .zero
  | .succ x => .succ (up d x)
  | .add x y => .add (up d x) (up d y)
  | .mul x y => .mul (up d x) (up d y)
  | .abs s a => .abs s (up (d+1) a)
  | .bot => .bot
  | .eq x y => .eq (up d x) (up d y)
  | .ap x y => .ap (up d x) (up d y)
  | .neg a => .neg (up d a)
  | .conj a b => .conj (up d a) (up d b)
  | .all s a => .all s (up (d+1) a)

theorem E.close_up (σ : Nat → E) (t : E) (d : Nat) (a : E) :
    E.close (E.cons t σ) d (E.up d a) = E.close σ d a := by
  induction a generalizing d with
  | slot j =>
    simp only [E.up]; split
    · rename_i h; simp [E.close, h]
    · rename_i h
      simp only [E.close, show ¬j+1 < d by omega, h, ↓reduceIte,
        show j+1-d = j-d+1 by omega, E.cons]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih | abs _ _ ih | all _ _ ih => simp [E.close, E.up, ih]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp [E.close, E.up, ih, jh]

theorem OK.insert {k Γ t K} (h : OK k Γ t K) (B Δ : List Nat) (e : Γ = B ++ Δ) (r : Nat) :
    OK k (B ++ (r::Δ)) (E.up B.length t) K := by
  induction h generalizing B with
  | @slot Γ j s g hk =>
    subst Γ
    simp only [E.up]; split
    · rename_i hj
      rw [List.getElem?_append_left hj] at g
      exact .slot (by rw [List.getElem?_append_left hj, g]) hk
    · rename_i hj
      rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at g
      apply OK.slot _ hk
      rw [List.getElem?_append_right (by omega), show j+1-B.length = (j-B.length)+1 by omega]
      exact g
  | p hk => exact .p hk
  | zero hk => exact .zero hk
  | succ _ ih => exact .succ (ih B e)
  | add _ _ ih jh => exact .add (ih B e) (jh B e)
  | mul _ _ ih jh => exact .mul (ih B e) (jh B e)
  | abs hs _ ih => exact .abs hs (ih (_::B) (by rw [e]; rfl))
  | bot => exact .bot
  | eq _ _ ih jh => exact .eq (ih B e) (jh B e)
  | ap _ _ ih jh => exact .ap (ih B e) (jh B e)
  | neg _ ih => exact .neg (ih B e)
  | conj _ _ ih jh => exact .conj (ih B e) (jh B e)
  | all hs _ ih => exact .all hs (ih (_::B) (by rw [e]; rfl))

theorem OK.close_self {k Γ t K} (h : OK k Γ t K) (σ : Nat → E) (d : Nat) (e : Γ.length ≤ d) :
    E.close σ d t = t := by
  induction h generalizing d with
  | @slot Γ j s g hk =>
    have u := (List.getElem?_eq_some_iff.mp g).choose
    simp [E.close, show j < d by omega]
  | p | zero | bot => rfl
  | succ _ ih | neg _ ih => simp [E.close, ih _ e]
  | abs _ _ ih | all _ _ ih => simp [E.close, ih _ (Nat.succ_le_succ e)]
  | add _ _ ih jh | mul _ _ ih jh | eq _ _ ih jh | ap _ _ ih jh | conj _ _ ih jh =>
    simp [E.close, ih _ e, jh _ e]

structure Base (k : Nat) (α : Type) where
  ctx : List Nat
  names : α → Nat → E
  wf : ∀ r j s, ctx[j]? = some s → OK k [] (names r j) (.obj s)
  inert : ∀ r j t d, E.plug t d (names r j) = names r j

variable {k : Nat} {α : Type} {s : S}

def plain (k : Nat) : Base k Unit where
  ctx := []
  names _ _ := .zero
  wf := by intros; simp_all
  inert := by intros; rfl

def Base.more (B : Base k α) (s : S) (h : s.level < k) : Base k (V k s × α) where
  ctx := s.level :: B.ctx
  names r := E.cons (tag r.1) (B.names r.2)
  wf := by
    intro r j t g; cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at g; subst t
      exact tag_ok r.1 h
    | succ i => exact B.wf r.2 i _ g
  inert := by
    intro r j t d; cases j with
    | zero => exact (tag_ok r.1 h).plug_inert t d (Nat.zero_le _)
    | succ i => exact B.inert r.2 i _ _

structure OT (B : Base k α) (s : S) (x : E) (v : α → V k s) : Prop where
  wf : OK k B.ctx x (.obj s.level)
  correct : ∀ r, E.close (B.names r) 0 x = tag (v r)

structure FT (B : Base k α) (x : E) (P : α → Fact k) : Prop where
  wf : OK k B.ctx x .fm
  correct : ∀ r, Bracket (E.close (B.names r) 0 x) (P r)

variable {B : Base k α} {x y : E} {v w : α → V k s} {P Q : α → Fact k}

theorem OT.push (p : OT B s x v) {t : S} (h : t.level < k) :
    OT (B.more t h) s (x.up 0) (fun r => v r.2) :=
  ⟨p.wf.insert [] B.ctx rfl t.level, fun r => (E.close_up _ _ _ _).trans (p.correct r.2)⟩

theorem OT.first (B : Base k α) {s : S} (h : s.level < k) :
    OT (B.more s h) s (.slot 0) (fun r => r.1) :=
  ⟨.slot (by rfl) h, by intro; rfl⟩

theorem OT.const (B : Base k α) (v : V k s) (h : s.level < k) :
    OT B s (tag v) (fun _ => v) :=
  ⟨(tag_ok v h).extend B.ctx, fun r => (tag_ok v h).close_self (B.names r) 0 (Nat.le_refl _)⟩

theorem OT.zero (B : Base k α) (h : 0 < k) : OT B .nat .zero (fun _ => z k) :=
  ⟨.zero h, by intro; rfl⟩

theorem OT.succ {v} (p : OT B .nat x v) : OT B .nat (.succ x) (fun r => su (v r)) :=
  ⟨.succ p.wf, by intro r; rw [E.close,p.correct]; rfl⟩
theorem OT.add {v w} (p : OT B .nat x v) (q : OT B .nat y w) :
    OT B .nat (.add x y) (fun r => plus (v r) (w r)) :=
  ⟨.add p.wf q.wf, by intro r; rw [E.close,p.correct,q.correct]; rfl⟩
theorem OT.mul {v w} (p : OT B .nat x v) (q : OT B .nat y w) :
    OT B .nat (.mul x y) (fun r => times (v r) (w r)) :=
  ⟨.mul p.wf q.wf, by intro r; rw [E.close,p.correct,q.correct]; rfl⟩

theorem OT.eq {v w} (p : OT B .nat x v) (q : OT B .nat y w) :
    FT B (.eq x y) (fun r => numeralE (v r) (w r)) :=
  ⟨.eq p.wf q.wf, by intro r; rw [E.close,p.correct,q.correct]; exact Bracket.eq _ _ _⟩
theorem OT.ap {f} (p : OT B (.set s) x f) (q : OT B s y v) :
    FT B (.ap x y) (fun r => action (f r) (v r)) :=
  ⟨.ap (s := s.level) p.wf q.wf, by intro r; rw [E.close,p.correct,q.correct]; exact action_law _ _⟩

theorem FT.bot (B : Base k α) : FT B .bot (fun _ => Fact.bot k) :=
  ⟨.bot,fun _ => Bracket.bot _⟩
theorem FT.neg (p : FT B x P) : FT B (.neg x) (fun r => (P r).dual) :=
  ⟨.neg p.wf,fun r => (p.correct r).not⟩
theorem FT.and (p : FT B x P) (q : FT B y Q) : FT B (.conj x y) (fun r => (P r).conj (Q r)) :=
  ⟨.conj p.wf q.wf,fun r => (p.correct r).and (q.correct r)⟩
theorem FT.imp (p : FT B x P) (q : FT B y Q) : FT B (.arr x y) (fun r => (P r).arr (Q r)) :=
  (p.and q.neg).neg
theorem FT.iff (p : FT B x P) (q : FT B y Q) : FT B (.iff x y) (fun r => (P r).iff (Q r)) :=
  (p.imp q).and (q.imp p)
theorem FT.or (p : FT B x P) (q : FT B y Q) : FT B (.disj x y) (fun r => (P r).disj (Q r)) :=
  (p.neg.and q.neg).neg

theorem FT.all {P : V k s × α → Fact k} (h : s.level < k) (p : FT (B.more s h) x P) :
    FT B (.all s.level x) (fun r => Fact.all (fun a => P (a,r))) := by
  refine ⟨.all h p.wf,?_⟩
  intro r
  apply Bracket.all tag (fun v => tag_ok v h) (fun n => ⟨fresh k s n,fresh_tag _ _ _⟩)
  intro v
  rw [E.beta_close _ (B.inert r)]
  exact p.correct (v,r)

theorem FT.ex {P : V k s × α → Fact k} (h : s.level < k) (p : FT (B.more s h) x P) :
    FT B (.ex s.level x) (fun r => Fact.ex (fun a => P (a,r))) :=
  (FT.all h p.neg).neg

theorem FT.offer {P : V k s × α → Fact k} (h : s.level < k) (p : FT (B.more s h) x P) (r : α) :
    Offered s (fun a => P (a,r)) := by
  refine ⟨E.close (B.names r) 1 x,p.wf.close_aux [s.level] B.ctx rfl _ (B.wf r),?_⟩
  intro v; rw [E.beta_close _ (B.inert r)]
  exact p.correct (v,r)

theorem FT.ground {P : Unit → Fact k} (p : FT (plain k) x P) : Bracket x (P ()) := by
  have g := p.correct ()
  rw [p.wf.close_self _ 0 (Nat.le_refl _)] at g
  exact g
end RichGentzen
