import SourceProofTransport.Source.StockGroundApplications
import ArithmeticCalculus.Embedding
import ArithmeticCalculus.Scope

/-! Target sortedness of full finite Stock syntax. No interpretation,
proof readback, or evaluator theorem is invoked. -/
namespace StockFiniteFormulaType
open Z3Source RichGentzen

theorem under {k : Nat} {Γ : List Nat} {x : E} {T : Kind} (h : OK k Γ x T) (s : Nat) :
    OK k (s::Γ) (x.up 0) T := h.insert [] Γ rfl s

theorem arr {k : Nat} {Γ : List Nat} {a b : E} (ha : OK k Γ a .fm) (hb : OK k Γ b .fm) :
    OK k Γ (.arr a b) .fm := .neg (.conj ha (.neg hb))

theorem iff {k : Nat} {Γ : List Nat} {a b : E} (ha : OK k Γ a .fm) (hb : OK k Γ b .fm) :
    OK k Γ (.iff a b) .fm := .conj (arr ha hb) (arr hb ha)

theorem invariant {k : Nat} {Γ : List Nat} {w : E} (h : 0 < k) (hw : OK k Γ w (.obj 1)) :
    OK k Γ w.invariant .fm := by
  have a : OK k (0::0::Γ) (.slot 1) (.obj 0) := .slot rfl h
  have b : OK k (0::0::Γ) (.slot 0) (.obj 0) := .slot rfl h
  have u := under (under hw 0) 0
  exact .all h (.all h (arr (.eq a b) (iff (.ap u a) (.ap u b))))

theorem induct {k : Nat} {Γ : List Nat} {w : E} (h : 0 < k) (hw : OK k Γ w (.obj 1)) :
    OK k Γ w.induct .fm := by
  have a : OK k (0::Γ) (.slot 0) (.obj 0) := .slot rfl h
  have u := under hw 0
  exact .conj (.ap hw (.zero h)) (.all h (arr (.ap u a) (.ap u (.succ a))))

theorem number {k : Nat} {Γ : List Nat} {w : E} (h : 1 < k) (hw : OK k Γ w (.obj 0)) :
    OK k Γ w.number .fm := by
  have n : 0 < k := by omega
  have P : OK k (1::Γ) (.slot 0) (.obj 1) := .slot rfl h
  exact .all h (arr (.conj (invariant n P) (induct n P)) (.ap P (under hw 1)))

theorem relation {k : Nat} {Γ : List Nat} (h : 1 < k) (s : SortTy) (hs : s.level < k)
    {a b : E} (ha : OK k Γ a (.obj s.level)) (hb : OK k Γ b (.obj s.level)) :
    OK k Γ (.equality s a b) .fm := by
  induction s generalizing Γ a b with
  | nat => exact .conj (number h ha) (.conj (number h hb) (.eq ha hb))
  | set t ih =>
    have d : t.level < k := Nat.lt_trans (Nat.lt_succ_self _) hs
    have x : OK k (t.level::t.level::Γ) (.slot 1) (.obj t.level) := .slot rfl d
    have y : OK k (t.level::t.level::Γ) (.slot 0) (.obj t.level) := .slot rfl d
    have u := under (under ha t.level) t.level
    have v := under (under hb t.level) t.level
    exact .all d (.all d (arr (ih d x y) (iff (.ap u x) (.ap v y))))

theorem guard {k : Nat} {Γ : List Nat} (h : 1 < k) {s : SortTy} (hs : s.level < k)
    {a : E} (ha : OK k Γ a (.obj s.level)) : OK k Γ (.guard s a) .fm := by
  cases s with
  | nat => exact number h ha
  | set t => exact relation h (.set t) hs ha ha

def Fits (k : Nat) (Γ : List Nat) (c : Ctx) (ν : Names) : Prop :=
  ∀ s i, c.allows s = true → i < c.depth s → OK k Γ (ν s i) (.obj s.level)

theorem Fits.enter {k : Nat} {Γ : List Nat} {c : Ctx} {ν : Names} (H : Fits k Γ c ν)
    {s : SortTy} (fit : s.level < k) : Fits k (s.level::Γ) (c.push s) (enter ν s) := by
  intro t i allow loc
  rw [Ctx.allows_push] at allow
  rw [Z3Source.OpenWf.depth allow] at loc
  by_cases eq : t = s
  · subst t
    cases i with
    | zero =>
      simpa only [RichGentzen.enter,↓reduceIte] using
        (show OK k (s.level::Γ) (.slot 0) (.obj s.level) from .slot rfl fit)
    | succ j =>
      have a : j < c.depth s := by simpa [Z3Source.under] using loc
      simpa only [RichGentzen.enter,↓reduceIte,Nat.succ_ne_zero,Nat.add_one_sub_one] using StockFiniteFormulaType.under (H s j allow a) s.level
  · have le : i < c.depth t := by simpa [Z3Source.under,eq] using loc
    simpa only [RichGentzen.enter,eq,↓reduceIte] using StockFiniteFormulaType.under (H t i allow le) s.level

theorem Fits.num {k : Nat} {Γ : List Nat} {c : Ctx} {ν : Names} (H : Fits k Γ c ν)
    (fit : 1 < k) (a : NumTm) (h : a.wf c = true) : OK k Γ (num ν a) (.obj 0) := by
  induction a with
  | var j =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    exact H .nat j u (of_decide_eq_true v)
  | zero => exact .zero (by omega)
  | succ a ih => exact .succ (ih h)
  | add a b il ir =>
    have e := Bool.and_eq_true_iff.mp h
    exact .add (il e.1) (ir e.2)
  | mul a b il ir =>
    have e := Bool.and_eq_true_iff.mp h
    exact .mul (il e.1) (ir e.2)

theorem Fits.obj {k : Nat} {Γ : List Nat} {c : Ctx} {ν : Names} (H : Fits k Γ c ν)
    (fit : 1 < k) {a : Tm} {s : SortTy} (ha : a.has c s = true) : OK k Γ (obj ν a) (.obj s.level) := by
  obtain ⟨wf,eq⟩ := (Z3Source.OpenWf.tm_has a c s).mp ha
  subst s
  cases a with
  | num t => exact H.num fit t wf
  | setVar t j =>
    have h := Bool.and_eq_true_iff.mp wf
    exact H (.set t) j h.1 (of_decide_eq_true h.2)

theorem Fits.form {k : Nat} {Γ : List Nat} {c : Ctx} {ν : Names} (H : Fits k Γ c ν)
    (fit : 1 < k) (len : c.length = k) {a : Fm} (ha : a.wf c = true) : OK k Γ (form ν a) .fm := by
  induction a generalizing Γ c ν with
  | bot => exact .bot
  | eq s a b =>
    have e := Bool.and_eq_true_iff.mp ha
    have d := Bool.and_eq_true_iff.mp e.1
    have hs : s.level < k := len ▸ (of_decide_eq_true d.1 : s.level < c.length)
    exact relation fit s hs (H.obj fit d.2) (H.obj fit e.2)
  | mem s a b =>
    have e := Bool.and_eq_true_iff.mp ha
    have d := Bool.and_eq_true_iff.mp e.1
    exact .ap (H.obj fit e.2) (H.obj fit d.2)
  | neg a ih => exact .neg (ih H len ha)
  | and a b il ir =>
    have e := Bool.and_eq_true_iff.mp ha
    exact .conj (il H len e.1) (ir H len e.2)
  | imp a b il ir =>
    have e := Bool.and_eq_true_iff.mp ha
    exact arr (il H len e.1) (ir H len e.2)
  | or a b il ir =>
    have e := Bool.and_eq_true_iff.mp ha
    exact .neg (.conj (.neg (il H len e.1)) (.neg (ir H len e.2)))
  | all s a ih =>
    have e := Bool.and_eq_true_iff.mp ha
    have h : s.level < k := len ▸ (of_decide_eq_true e.1 : s.level < c.length)
    have binder : OK k (s.level::Γ) (.guard s (.slot 0)) .fm := guard fit h (.slot rfl h)
    exact .all h (arr binder (ih (H.enter h) ((Ctx.push_length c s).trans len) e.2))
  | ex s a ih =>
    have e := Bool.and_eq_true_iff.mp ha
    have h : s.level < k := len ▸ (of_decide_eq_true e.1 : s.level < c.length)
    have binder : OK k (s.level::Γ) (.guard s (.slot 0)) .fm := guard fit h (.slot rfl h)
    exact .neg (.all h (.neg (.conj binder (ih (H.enter h) ((Ctx.push_length c s).trans len) e.2))))

end StockFiniteFormulaType
