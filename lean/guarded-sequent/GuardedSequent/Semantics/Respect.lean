import GuardedSequent.Semantics.Translate
/-! The guard relation is a partial equivalence relation. Every well-scoped
stock formula respects related environments at all future contexts. -/
namespace RichGentzen
open Z3Source

variable {k : Nat} {C D : Br} {s : S} {c : Ctx} {ρ σ : Env k}

def Stable (c : Ctx) (ρ σ : Env k) (C : Br) :=
  ∀ s i, c.allows s = true → i < c.depth s → Rel s (ρ s i) (σ s i) C

theorem Stable.mono (h : Stable c ρ σ C) (d : C ⊆ D) : Stable c ρ σ D :=
  fun s i a n => (Rel s _ _).mono (h s i a n) d

theorem Stable.more (h : Stable c ρ σ C) {u v : V k s} (e : Rel s u v C) :
    Stable (c.push s) (ins ρ s 0 u) (ins σ s 0 v) C := by
  intro t i a j
  rw [Ctx.allows_push] at a
  rw [OpenWf.depth a] at j
  by_cases b : t = s
  · subst t
    cases i with
    | zero => simpa only [ins_here] using e
    | succ i =>
      rw [ins_tail,ins_tail]
      exact h s i a (by simpa [under] using j)
  · rw [ins_ne _ _ _ _ _ b,ins_ne _ _ _ _ _ b]
    exact h t i a (by simpa [under,b] using j)

theorem Stable.num (h : Stable c ρ σ C) (hk : 1 < k) {x : NumTm} (p : x.wf c = true) :
    Rel .nat (nv ρ x) (nv σ x) C := by
  induction x with
  | var i =>
    simp only [NumTm.wf,Bool.and_eq_true,decide_eq_true_eq] at p
    exact h _ _ p.1 p.2
  | zero => exact Good.refl hk (N.zero _)
  | succ _ ih =>
    have q := ih p
    exact ⟨N.succ q.1,N.succ q.2.1,HasEq.succ q.2.2⟩
  | add _ _ ih jh =>
    simp only [NumTm.wf,Bool.and_eq_true] at p
    have q := ih p.1
    have r := jh p.2
    exact ⟨N.add hk q.1 r.1,N.add hk q.2.1 r.2.1,HasEq.add q.2.2 r.2.2⟩
  | mul _ _ ih jh =>
    simp only [NumTm.wf,Bool.and_eq_true] at p
    have q := ih p.1
    have r := jh p.2
    exact ⟨N.mul hk q.1 r.1,N.mul hk q.2.1 r.2.1,HasEq.mul q.2.2 r.2.2⟩

theorem Stable.obj (h : Stable c ρ σ C) (hk : 1 < k) {x : Tm} (p : x.has c s = true) :
    Rel s (tv ρ s x) (tv σ s x) C := by
  obtain ⟨g,e⟩ := (OpenWf.tm_has x c s).mp p
  subst s
  cases x with
  | num x => exact h.num hk g
  | setVar t i =>
    simp only [Tm.wf,Bool.and_eq_true,decide_eq_true_eq] at g
    simpa only [Tm.ty,tv,↓reduceIte] using h (.set t) i g.1 g.2

def Same (C : Br) (X Y : Fact k) := ∀ D, C ⊆ D → (X D ↔ Y D)

namespace Same
variable {X X' Y Y' : Fact k}

theorem neg (h : Same C X Y) : Same C X.dual Y.dual :=
  fun _ e => ⟨fun p R d q => p R d ((h R (e.trans d)).mpr q),
              fun p R d q => p R d ((h R (e.trans d)).mp q)⟩

theorem conj (h : Same C X Y) (j : Same C X' Y') : Same C (X.conj X') (Y.conj Y') :=
  fun D e => and_congr (h D e) (j D e)

theorem disj (h : Same C X Y) (j : Same C X' Y') : Same C (X.disj X') (Y.disj Y') :=
  (h.neg.conj j.neg).neg

theorem imp (h : Same C X Y) (j : Same C X' Y') : Same C (X.arr X') (Y.arr Y') :=
  (h.conj j.neg).neg

theorem all {α : Type} {P Q : α → Fact k} (h : ∀ i, Same C (P i) (Q i)) :
    Same C (Fact.all P) (Fact.all Q) := fun D e => forall_congr' (fun i => h i D e)

theorem ex {α : Type} {P Q : α → Fact k} (h : ∀ i, Same C (P i) (Q i)) :
    Same C (Fact.ex P) (Fact.ex Q) := (all (fun i => (h i).neg)).neg

theorem guarded (h : ∀ D, C ⊆ D → X D → (Y D ↔ Y' D)) :
    Same C (X.arr Y) (X.arr Y') := by
  intro D d
  exact ⟨fun p => Fact.introArr (fun R e x => (h R (d.trans e) x).mp (Fact.applyArrAt p e x)),
    fun p => Fact.introArr (fun R e x => (h R (d.trans e) x).mpr (Fact.applyArrAt p e x))⟩

theorem guarding (h : ∀ D, C ⊆ D → X D → (Y D ↔ Y' D)) :
    Same C (X.conj Y) (X.conj Y') :=
  fun D d => ⟨fun p => ⟨p.1,(h D d p.1).mp p.2⟩,fun p => ⟨p.1,(h D d p.1).mpr p.2⟩⟩

end Same

theorem Stable.resp (h : Stable c ρ σ C) (hk : 1 < k) {a : Fm} (p : a.wf c = true) :
    Same C (ev ρ a) (ev σ a) := by
  induction a generalizing c ρ σ C with
  | bot => exact fun _ _ => Iff.rfl
  | eq s x y =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    intro D d
    have u := (h.mono d).obj hk p.1.2
    have v := (h.mono d).obj hk p.2
    exact ⟨fun q => Rel.trans (Rel.symm u) (Rel.trans q v),
      fun q => Rel.trans u (Rel.trans q (Rel.symm v))⟩
  | mem s x y =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    intro D d
    have u := (h.mono d).obj hk p.1.2
    have v := (h.mono d).obj hk p.2
    have b := Fact.applyArr (v _ _) u
    exact ⟨Fact.applyArr b.1,Fact.applyArr b.2⟩
  | neg _ ih => exact (ih h p).neg
  | imp _ _ ih jh =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    exact (ih h p.1).imp (jh h p.2)
  | and _ _ ih jh =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    exact (ih h p.1).conj (jh h p.2)
  | or _ _ ih jh =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    exact (ih h p.1).disj (jh h p.2)
  | all s a ih =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    rw [ev,ev]
    apply Same.all
    intro v
    apply Same.guarded
    intro D d q
    exact ih ((h.mono d).more (Good.refl hk q)) p.2 D (List.Subset.refl _)
  | ex s a ih =>
    simp only [Fm.wf,Bool.and_eq_true] at p
    rw [ev,ev]
    apply Same.ex
    intro v
    apply Same.guarding
    intro D d q
    exact ih ((h.mono d).more (Good.refl hk q)) p.2 D (List.Subset.refl _)

theorem Stable.comp (h : Stable c ρ ρ C) (hk : 1 < k) (l : c.length = k)
    (g : c.allows (.set s) = true) {a : Fm} (p : a.wf (c.push s) = true) :
    ev ρ (compFormula s a) C := by
  have lower := OpenWf.below g
  obtain ⟨w,d⟩ := (stockOffer ρ hk l lower p).witness
  apply Fact.introEx (P := fun v => (Good (.set s) v).conj (ev (ins ρ (.set s) 0 v) (specFormula s a))) w
  constructor
  · intro u v
    apply Fact.introArr
    intro D e b
    rw [d,d]
    exact ⟨Fact.introArr (fun R f x => ⟨(Good s _).mono (Rel.right b) f,
      (((h.mono e).more b).resp hk p R f).mp x.2⟩),
      Fact.introArr (fun R f x => ⟨(Good s _).mono (Rel.left b) f,
      (((h.mono e).more b).resp hk p R f).mpr x.2⟩)⟩
  · intro u
    apply Fact.introArr
    intro D e b
    simp only [Fm.iff,ev,tv_var0]
    have diff : s ≠ SortTy.set s := fun x => Nat.ne_of_lt (Nat.lt_succ_self s.level) (congrArg SortTy.level x)
    have eqx : tv (ins (ins ρ (.set s) 0 w) s 0 u) (.set s) (.setVar s 0) = w := by
      simp [tv,ins,Ne.symm diff]
    rw [ins_here,eqx,d,ins_weave,show under (.set s) s 0 = 0 by simp [under,Ne.symm diff],ev_lift]
    exact ⟨Fact.introArr (fun _ _ r => r.2),
      Fact.introArr (fun _ f r => ⟨(Good s _).mono b f,r⟩)⟩

end RichGentzen
