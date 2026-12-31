
import ParameterFreeReaders.ChronologicalCPS

namespace ParameterFreeReaders

/-- A type is admitted at a finite level when every binder is
parameter-free and the type's universal depth does not exceed m. -/
def AtLevel (m : Nat) (a : Ty) : Prop := a.parameterFree ∧ a.level≤m

theorem natAtLevel (m : Nat) : AtLevel m .nat := ⟨True.intro,Nat.zero_le _⟩

theorem arrowAtLevel {m : Nat} {a b : Ty} (ha : AtLevel m a) (hb : AtLevel m b) :
    AtLevel m (.arr a b) := ⟨⟨ha.1,hb.1⟩,Nat.max_le.mpr ⟨ha.2,hb.2⟩⟩

/-- Independent per-derivation level guard. Every variable, lambda
domain, specialization operand/result and introduced universal meets
the bound, and all premise derivations use the same level m. -/
inductive LevelTyped (m : Nat) : List Ty → Term → Ty → Prop where
  | var {Γ i a} : Γ[i]?=some a → AtLevel m a → LevelTyped m Γ (.var i) a
  | num {Γ n} : LevelTyped m Γ (.num n) .nat
  | lam {Γ a b t} : AtLevel m a → LevelTyped m (a::Γ) t b →
      LevelTyped m Γ (.lam t) (.arr a b)
  | app {Γ a b f x} : LevelTyped m Γ f (.arr a b) → LevelTyped m Γ x a →
      LevelTyped m Γ (.app f x) b
  | gen {Γ a t} : a.closedAt 1 → a.level+1≤m →
      LevelTyped m (Γ.map (Ty.rename Nat.succ)) t a → LevelTyped m Γ (.gen t) (.all a)
  | spec {Γ a b t} : AtLevel m a → AtLevel m (b.instantiate a) →
      LevelTyped m Γ t (.all b) → LevelTyped m Γ (.spec t) (b.instantiate a)
  | draw {Γ} : LevelTyped m Γ .draw .nat
  | recur {Γ a n z s} : LevelTyped m Γ n .nat → LevelTyped m Γ z a →
      LevelTyped m Γ s (.arr .nat (.arr a a)) → LevelTyped m Γ (.recur n z s) a
  | prim {Γ c t u} : LevelTyped m Γ t .nat → LevelTyped m Γ u .nat →
      LevelTyped m Γ (.prim c t u) .nat

theorem LevelTyped.atLevel {m Γ t a} (h : LevelTyped m Γ t a) : AtLevel m a := by
  induction h with
  | var _ h => exact h
  | num | draw | prim => exact natAtLevel m
  | lam h _ ih => exact arrowAtLevel h ih
  | app _ _ ih _ => exact ⟨ih.1.2,Nat.le_trans (Nat.le_max_right _ _) ih.2⟩
  | gen h hl _ ih => exact ⟨⟨h,ih.1⟩,hl⟩
  | spec _ h _ _ => exact h
  | recur _ _ _ _ ih _ => exact ih

theorem LevelTyped.typed {m Γ t a} (h : LevelTyped m Γ t a) : Typed Γ t a := by
  induction h with
  | var h ha => exact .var h ha.1
  | num => exact .num
  | lam ha _ ih => exact .lam ha.1 ih
  | app _ _ ihf ihx => exact .app ihf ihx
  | gen hc _ _ ih => exact .gen hc ih
  | spec ha hb _ ih => exact .spec ha.1 hb.1 ih
  | draw => exact .draw
  | recur _ _ _ ihn ihz ihs => exact .recur ihn ihz ihs
  | prim _ _ iht ihu => exact .prim iht ihu

theorem LevelTyped.renameTerm {m Γ t a} (h : LevelTyped m Γ t a) (Δ : List Ty)
    (r : Nat → Nat) (hr : ∀ i b, Γ[i]?=some b → Δ[r i]?=some b) :
    LevelTyped m Δ (t.rename r) a := by
  induction h generalizing Δ r with
  | var lookup pf => exact .var (hr _ _ lookup) pf
  | num => exact .num
  | lam pf _ ih =>
    apply LevelTyped.lam pf
    apply ih
    intro i b hb
    cases i with
    | zero => exact hb
    | succ i => exact hr i b hb
  | app _ _ ihf ihx => exact .app (ihf _ _ hr) (ihx _ _ hr)
  | @gen Γ a t hc hl _ ih =>
    apply LevelTyped.gen hc hl
    apply ih
    intro i b hb
    rw [List.getElem?_map] at hb ⊢
    cases h : Γ[i]? with
    | none => simp [h] at hb
    | some a' =>
      simp [h] at hb
      subst b
      rw [hr i a' h]
      rfl
  | spec pf pr _ ih => exact .spec pf pr (ih _ _ hr)
  | draw => exact .draw
  | recur _ _ _ ihn ihz ihs => exact .recur (ihn _ _ hr) (ihz _ _ hr) (ihs _ _ hr)
  | prim _ _ iht ihu => exact .prim (iht _ _ hr) (ihu _ _ hr)

theorem LevelTyped.weakenTerm {m Γ t a} (h : LevelTyped m Γ t a) (b : Ty) :
    LevelTyped m (b::Γ) t.weaken a := h.renameTerm _ _ (fun _ _ h => h)

theorem LevelTyped.closedInContext {m t a} (h : LevelTyped m [] t a) (Γ : List Ty) :
    LevelTyped m Γ t a := by
  have hr := h.renameTerm Γ id (fun i b hb => by simp at hb)
  simpa [Term.rename_id] using hr

theorem LevelTyped.mono {m n Γ t a} (h : LevelTyped m Γ t a) (hm : m≤n) :
    LevelTyped n Γ t a := by
  have cap {a : Ty} (h : AtLevel m a) : AtLevel n a := ⟨h.1,Nat.le_trans h.2 hm⟩
  induction h with
  | var lookup h => exact .var lookup (cap h)
  | num => exact .num
  | lam h _ ih => exact .lam (cap h) ih
  | app _ _ ihf ihx => exact .app ihf ihx
  | gen hc hl _ ih => exact .gen hc (Nat.le_trans hl hm) ih
  | spec h ha _ ih => exact .spec (cap h) (cap ha) ih
  | draw => exact .draw
  | recur _ _ _ ihn ihz ihs => exact .recur ihn ihz ihs
  | prim _ _ iht ihu => exact .prim iht ihu

namespace CPS

theorem M_atLevel {m A} (h : AtLevel m A) : AtLevel m (M A) :=
  ⟨M_pf h.1,by simpa [M_level] using h.2⟩

theorem V_atLevel {m A} (h : AtLevel m A) : AtLevel m (V A) :=
  ⟨V_pf h.1,by simpa [V_level] using h.2⟩

theorem continuationAtLevel {m A} (h : AtLevel m A) : AtLevel m (.arr A (.arr .nat .nat)) :=
  arrowAtLevel h (arrowAtLevel (natAtLevel m) (natAtLevel m))

theorem retLevelTyped {m Γ v A} (hv : LevelTyped m Γ v A) :
    LevelTyped m Γ (ret v) (M A) := by
  have kp := continuationAtLevel hv.atLevel
  apply LevelTyped.lam (natAtLevel m)
  apply LevelTyped.lam kp
  exact .app (.app (.var rfl kp) (hv.renameTerm _ _ (fun _ _ h => h))) (.var rfl (natAtLevel m))

theorem bindLevelTyped {m Γ x y A B}
    (ha : AtLevel m A) (hb : AtLevel m B)
    (hx : LevelTyped m Γ x (M A)) (hy : LevelTyped m (A::Γ) y (M B)) :
    LevelTyped m Γ (bind x y) (M B) := by
  let K := Ty.arr B (.arr .nat .nat)
  have kp : AtLevel m K := continuationAtLevel hb
  let Γs := K::Ty.nat::Γ
  let Γa := Ty.nat::A::Γs
  have hx' : LevelTyped m Γs (x.rename (fun i => i+2)) (M A) :=
    hx.renameTerm _ _ (fun _ _ h => h)
  have hy' : LevelTyped m Γa (y.rename (fun i => match i with | 0 => 1 | j+1 => j+4)) (M B) := by
    apply hy.renameTerm
    intro i b h
    cases i with
    | zero => exact h
    | succ i => exact h
  have cont : LevelTyped m Γs
    (.lam (.lam (.app (.app (y.rename (fun i => match i with | 0 => 1 | j+1 => j+4))
      (.var 0)) (.var 2)))) (.arr A (.arr .nat .nat)) :=
    .lam ha (.lam (natAtLevel m) (.app (.app hy' (.var rfl (natAtLevel m))) (.var rfl kp)))
  exact .lam (natAtLevel m) (.lam kp (.app (.app hx' (.var rfl (natAtLevel m))) cont))

theorem loopStepLevelTyped (m : Nat) (A : Ty) (Γ : List Ty) (ha : AtLevel m A) :
    LevelTyped m (stepTy A::A::Ty.nat::Γ) loopStep (.arr .nat (.arr (M A) (M A))) := by
  have mp := M_atLevel ha
  have fp := arrowAtLevel ha mp
  have sp : AtLevel m (stepTy A) := arrowAtLevel (natAtLevel m) (M_atLevel fp)
  let Γ' := M A::Ty.nat::stepTy A::A::Ty.nat::Γ
  let Γa := A::Γ'
  have hold : LevelTyped m Γ' (.var 0) (M A) := .var rfl mp
  have step : LevelTyped m Γa (.app (.var 3) (.var 2)) (M (.arr A (M A))) :=
    .app (.var rfl sp) (.var rfl (natAtLevel m))
  have applyStep : LevelTyped m (Ty.arr A (M A)::Γa) (.app (.var 0) (.var 1)) (M A) :=
    .app (.var rfl fp) (.var rfl ha)
  exact .lam (natAtLevel m) (.lam mp (bindLevelTyped ha ha hold (bindLevelTyped fp ha step applyStep)))

/-- Every intermediate type in a translated derivation stays within
the original universal level budget, provided the closed numerical
service is itself level zero (or lower than that budget). -/
theorem translateLevelTyped {m Γ t a} (h : LevelTyped m Γ t a) (readCode : Nat) (service : Term)
    (hs : LevelTyped 0 [] service (.arr .nat (M .nat))) :
    LevelTyped m (Γ.map V) (translate readCode service t) (M (V a)) := by
  induction h with
  | var lookup pf =>
    apply retLevelTyped
    apply LevelTyped.var
    · rw [List.getElem?_map,lookup]; rfl
    · exact V_atLevel pf
  | num => exact retLevelTyped .num
  | lam pf _ ih => exact retLevelTyped (.lam (V_atLevel pf) ih)
  | @app Γ a b f x hf hx ihf ihx =>
    have pa := V_atLevel hx.atLevel
    have pb : AtLevel m (V b) := V_atLevel ⟨hf.atLevel.1.2,Nat.le_trans (Nat.le_max_right _ _) hf.atLevel.2⟩
    have pf := arrowAtLevel pa (M_atLevel pb)
    exact bindLevelTyped pf pb ihf
      (bindLevelTyped pa pb (ihx.weakenTerm _) (.app (.var rfl pf) (.var rfl pa)))
  | @gen Γ a t hc hl ht ih =>
    apply retLevelTyped
    apply LevelTyped.gen (M_closed (V_closed hc))
    · simpa [M_level,V_level] using hl
    · simpa only [List.map_map,Function.comp_def,V_rename] using ih
  | @spec Γ a b t pa pr ht ih =>
    have pp := V_atLevel ht.atLevel
    have pa' := V_atLevel pa
    have pr' := V_atLevel pr
    apply bindLevelTyped pp pr' ih
    have e := V_instantiate a b
    rw [e,← M_instantiate]
    apply LevelTyped.spec pa'
    · rw [M_instantiate,← e]; exact M_atLevel pr'
    · exact .var rfl pp
  | draw => exact retLevelTyped .draw
  | @recur Γ a n z s hn hz hs' ihn ihz ihs =>
    have ha := V_atLevel hz.atLevel
    have sp : AtLevel m (stepTy (V a)) :=
      arrowAtLevel (natAtLevel m) (M_atLevel (arrowAtLevel ha (M_atLevel ha)))
    apply bindLevelTyped (A := Ty.nat) (B := V a) (natAtLevel m) ha ihn
    apply bindLevelTyped ha ha (ihz.weakenTerm _)
    apply bindLevelTyped sp ha (ihs.weakenTerm _ |>.weakenTerm _)
    exact .recur (.var rfl (natAtLevel m)) (retLevelTyped (.var rfl ha))
      (loopStepLevelTyped _ _ _ ha)
  | prim ht hu iht ihu =>
    apply bindLevelTyped (A := Ty.nat) (B := Ty.nat) (natAtLevel m) (natAtLevel m) iht
    apply bindLevelTyped (A := Ty.nat) (B := Ty.nat) (natAtLevel m) (natAtLevel m) (ihu.weakenTerm _)
    split
    · exact .app ((hs.mono (Nat.zero_le m)).closedInContext _) (.var rfl (natAtLevel m))
    · exact retLevelTyped (.prim (.var rfl (natAtLevel m)) (.var rfl (natAtLevel m)))

#print axioms translateLevelTyped

end CPS
end ParameterFreeReaders

