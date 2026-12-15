import PAKit.ObjectConOrd

/-!
# Concrete `PAKit.Buchholz` Oracle for `StairCore.ObjectCon` (`ObjectConOracle`)

Exports inside `PAKit.Buchholz` (zero custom axioms):
1. Generic bound-variable alpha-renamer `renameFormAbove` and equivalence `renameFormAbove_iff`,
   instantiated to `allRowsHi := renameFormAbove 11 830 allRows` (`allRows_iff_allRowsHi`),
   `allRows830`, `railBound830`, `gPRowAt`, and `CtxRowCap` (all binders in `[830, 853)`).
2. The 7 oracle tag constructors (`tagAllId`, `tagAllGen`, `tagAllDist`, `tagAllVac`, `tagAllInd`,
   `tagLazyId`, `tagLazyRow`) and `paOracle : BuchholzOracle` with all 12 fields proved.
3. Direct introduction helpers (`paAllLeaf_*`, `paLazyLeaf_*`) and `ctxRowCap_intro` /
   `ctxRowCap_unpack` for `ObjectConEmbed1` and `ObjectConEmbed2`.
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls BeeperPA.Spec.TraceEncoding
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel
open StairCore.ObjectCon (slot row premise clauseAt allRows clauses railB railC shift shiftTest CExpr Goal Clause Test)
open StairCore.ObjectConPA (capTerm)

set_option autoImplicit false

/-! ## 1. Bound-Variable Alpha-Renamer (`renameFormAbove`) and `allRowsHi` / `allRows830` -/

def renameVarAbove (lo δ v : Nat) : Nat := if v < lo then v else v + δ

def renameTermAbove (lo δ : Nat) : Term → Term
  | .var v => .var (renameVarAbove lo δ v)
  | .zero => .zero
  | .succ t => .succ (renameTermAbove lo δ t)
  | .add a b => .add (renameTermAbove lo δ a) (renameTermAbove lo δ b)
  | .mul a b => .mul (renameTermAbove lo δ a) (renameTermAbove lo δ b)

def renameFormAbove (lo δ : Nat) : Form → Form
  | .eq a b => .eq (renameTermAbove lo δ a) (renameTermAbove lo δ b)
  | .lt a b => .lt (renameTermAbove lo δ a) (renameTermAbove lo δ b)
  | .neg a => .neg (renameFormAbove lo δ a)
  | .imp a b => .imp (renameFormAbove lo δ a) (renameFormAbove lo δ b)
  | .all v a => .all (renameVarAbove lo δ v) (renameFormAbove lo δ a)

def NoShadow : Form → Prop
  | .eq _ _ => True
  | .lt _ _ => True
  | .neg a => NoShadow a
  | .imp a b => NoShadow a ∧ NoShadow b
  | .all v a => v ∉ boundVars a ∧ NoShadow a

private theorem noShadow_of_boundIn_step {lo hi v : Nat} {a : Form}
    (h : AllBoundIn lo hi a) (hv : v < lo ∨ hi ≤ v) (ha : NoShadow a) : NoShadow (.all v a) :=
  ⟨fun hm => by have := h v hm; omega, ha⟩

private theorem noShadow_and {a b : Form} (ha : NoShadow a) (hb : NoShadow b) : NoShadow (.and a b) :=
  ⟨ha, hb⟩

private theorem noShadow_or {a b : Form} (ha : NoShadow a) (hb : NoShadow b) : NoShadow (.or a b) :=
  ⟨ha, hb⟩

private theorem noShadow_ex {v : Nat} {a : Form} (hv : v ∉ boundVars a) (ha : NoShadow a) : NoShadow (.ex v a) :=
  ⟨hv, ha⟩

private theorem exList_freeVars_sub : ∀ (ys : List Nat) (p : Form) (z : Nat),
    z ∈ (exList ys p).freeVars → z ∈ p.freeVars ∧ z ∉ ys
  | [], _, _, hz => ⟨hz, by simp⟩
  | y :: ys, p, z, hz => by
    simp only [exList, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases exList_freeVars_sub ys p z hz.1 with ⟨hp, hys⟩
    exact ⟨hp, fun hm => by rcases List.mem_cons.mp hm with rfl | h'; exact hz.2 rfl; exact hys h'⟩

private theorem mem_freeVars_and (a b : Form) {z : Nat} :
    z ∈ (Form.and a b).freeVars ↔ z ∈ a.freeVars ∨ z ∈ b.freeVars := by
  simp [Form.and, Form.freeVars]

private theorem mem_freeVars_or (a b : Form) {z : Nat} :
    z ∈ (Form.or a b).freeVars ↔ z ∈ a.freeVars ∨ z ∈ b.freeVars := by
  simp [Form.or, Form.freeVars]

theorem renameTermAbove_vars (lo δ : Nat) (t : Term) (z : Nat) :
    z ∈ (renameTermAbove lo δ t).vars ↔ ∃ v ∈ t.vars, z = renameVarAbove lo δ v := by
  induction t with
  | var v => simp [renameTermAbove, Term.vars]
  | zero => simp [renameTermAbove, Term.vars]
  | succ t ih => simp [renameTermAbove, Term.vars, ih]
  | add a b iha ihb =>
    simp only [renameTermAbove, Term.vars, List.mem_append, iha, ihb]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, Or.inl hv, rfl⟩
      · exact ⟨v, Or.inr hv, rfl⟩
    · rintro ⟨v, hv | hv, rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
  | mul a b iha ihb =>
    simp only [renameTermAbove, Term.vars, List.mem_append, iha, ihb]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, Or.inl hv, rfl⟩
      · exact ⟨v, Or.inr hv, rfl⟩
    · rintro ⟨v, hv | hv, rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩

theorem renameFormAbove_boundVars (lo δ : Nat) (f : Form) (z : Nat) :
    z ∈ boundVars (renameFormAbove lo δ f) ↔ ∃ v ∈ boundVars f, z = renameVarAbove lo δ v := by
  induction f with
  | eq a b => simp [renameFormAbove, boundVars]
  | lt a b => simp [renameFormAbove, boundVars]
  | neg a ih => simp [renameFormAbove, boundVars, ih]
  | imp a b iha ihb =>
    simp only [renameFormAbove, boundVars, List.mem_append, iha, ihb]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, Or.inl hv, rfl⟩
      · exact ⟨v, Or.inr hv, rfl⟩
    · rintro ⟨v, hv | hv, rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
  | all v a ih =>
    simp only [renameFormAbove, boundVars, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact ⟨v, Or.inl rfl, rfl⟩
      · exact ⟨w, Or.inr hw, rfl⟩
    · rintro ⟨w, rfl | hw, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w, hw, rfl⟩

theorem renameFormAbove_freeVars (lo δ : Nat) (f : Form) (z : Nat) :
    z ∈ (renameFormAbove lo δ f).freeVars ↔ ∃ v ∈ f.freeVars, z = renameVarAbove lo δ v := by
  induction f with
  | eq a b =>
    simp only [renameFormAbove, Form.freeVars, List.mem_append, renameTermAbove_vars]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, Or.inl hv, rfl⟩
      · exact ⟨v, Or.inr hv, rfl⟩
    · rintro ⟨v, hv | hv, rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
  | lt a b =>
    simp only [renameFormAbove, Form.freeVars, List.mem_append, renameTermAbove_vars]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, Or.inl hv, rfl⟩
      · exact ⟨v, Or.inr hv, rfl⟩
    · rintro ⟨v, hv | hv, rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
  | neg a ih => simp [renameFormAbove, Form.freeVars, ih]
  | imp a b iha ihb =>
    simp only [renameFormAbove, Form.freeVars, List.mem_append, iha, ihb]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, Or.inl hv, rfl⟩
      · exact ⟨v, Or.inr hv, rfl⟩
    · rintro ⟨v, hv | hv, rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
  | all v a ih =>
    have hinj : ∀ x y, renameVarAbove lo δ x = renameVarAbove lo δ y → x = y := by
      intro x y h; unfold renameVarAbove at h; split at h <;> split at h <;> omega
    simp only [renameFormAbove, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, ih]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hne⟩
      exact ⟨w, ⟨hw, fun h => hne (h ▸ rfl)⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hne⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, fun h => hne (hinj w v h)⟩

def substShiftBackT (δ : Nat) : List Nat → Term → Term
  | [], t => t
  | v :: vs, t => (substShiftBackT δ vs t).subst (v + δ) (.var v)

def substShiftBack (δ : Nat) : List Nat → Form → Form
  | [], f => f
  | v :: vs, f => (substShiftBack δ vs f).subst (v + δ) (.var v)

private theorem substShiftBackT_succ (δ : Nat) (vs : List Nat) (t : Term) :
    substShiftBackT δ vs (.succ t) = .succ (substShiftBackT δ vs t) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [substShiftBackT, ih, Term.subst]

private theorem substShiftBackT_add (δ : Nat) (vs : List Nat) (a b : Term) :
    substShiftBackT δ vs (.add a b) = .add (substShiftBackT δ vs a) (substShiftBackT δ vs b) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [substShiftBackT, ih, Term.subst]

private theorem substShiftBackT_mul (δ : Nat) (vs : List Nat) (a b : Term) :
    substShiftBackT δ vs (.mul a b) = .mul (substShiftBackT δ vs a) (substShiftBackT δ vs b) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [substShiftBackT, ih, Term.subst]

private theorem substShiftBackT_zero (δ : Nat) (vs : List Nat) :
    substShiftBackT δ vs .zero = .zero := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [substShiftBackT, ih, Term.subst]

private theorem substShiftBack_eq (δ : Nat) (vs : List Nat) (a b : Term) :
    substShiftBack δ vs (.eq a b) = .eq (substShiftBackT δ vs a) (substShiftBackT δ vs b) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [substShiftBack, substShiftBackT, ih, Form.subst]

private theorem substShiftBack_lt (δ : Nat) (vs : List Nat) (a b : Term) :
    substShiftBack δ vs (.lt a b) = .lt (substShiftBackT δ vs a) (substShiftBackT δ vs b) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [substShiftBack, substShiftBackT, ih, Form.subst]

private theorem substShiftBack_neg (δ : Nat) (vs : List Nat) (a : Form) :
    substShiftBack δ vs (.neg a) = .neg (substShiftBack δ vs a) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [substShiftBack, ih, Form.subst]

private theorem substShiftBack_imp (δ : Nat) (vs : List Nat) (a b : Form) :
    substShiftBack δ vs (.imp a b) = .imp (substShiftBack δ vs a) (substShiftBack δ vs b) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [substShiftBack, ih, Form.subst]

private theorem substShiftBack_all_eq_filter (δ : Nat) (v : Nat) (vs : List Nat) (a : Form) :
    substShiftBack δ vs (.all (v + δ) a) = .all (v + δ) (substShiftBack δ (vs.filter (· != v)) a) := by
  induction vs with
  | nil => rfl
  | cons w ws ih =>
    simp only [substShiftBack, ih, List.filter]
    by_cases h : w = v
    · subst h; simp [Form.subst]
    · have hne : (w != v) = true := bne_iff_ne.mpr h
      have hne2 : v + δ ≠ w + δ := by omega
      simp only [hne, substShiftBack, Form.subst, if_neg hne2]

private theorem substShiftBackT_var_lt {lo hi δ : Nat}
    (vs : List Nat) (hvs : ∀ w ∈ vs, lo ≤ w ∧ w < hi) {x : Nat} (hx : x < lo) :
    substShiftBackT δ vs (.var x) = .var x := by
  induction vs with
  | nil => rfl
  | cons w ws ih =>
    have hw := hvs w List.mem_cons_self
    have ih' := ih (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
    simp only [substShiftBackT, ih', Term.subst, if_neg (show x ≠ w + δ by omega)]

private theorem substShiftBackT_var_mem {lo hi δ : Nat} (hDisj : hi ≤ lo + δ)
    (vs : List Nat) (hvs : ∀ w ∈ vs, lo ≤ w ∧ w < hi) {x : Nat} (hx : x ∈ vs) :
    substShiftBackT δ vs (.var (x + δ)) = .var x := by
  induction vs with
  | nil => cases hx
  | cons w ws ih =>
    have hw := hvs w List.mem_cons_self
    have hws : ∀ u ∈ ws, lo ≤ u ∧ u < hi := fun u hu => hvs u (List.mem_cons_of_mem _ hu)
    by_cases hmem : x ∈ ws
    · have ih' := ih hws hmem
      have hxR := hws x hmem
      simp only [substShiftBackT, ih', Term.subst, if_neg (show x ≠ w + δ by omega)]
    · rcases List.mem_cons.mp hx with rfl | h'
      · have hnot : ∀ (ls : List Nat), (∀ u ∈ ls, lo ≤ u ∧ u < hi) → x ∉ ls →
            substShiftBackT δ ls (.var (x + δ)) = .var (x + δ) := by
          intro ls; induction ls with
          | nil => intro _ _; rfl
          | cons u us ihu =>
            intro hus hxn
            have hux : u ≠ x := fun h => hxn (h ▸ List.mem_cons_self)
            have ih'' := ihu (fun y hy => hus y (List.mem_cons_of_mem _ hy)) (fun h => hxn (List.mem_cons_of_mem _ h))
            simp only [substShiftBackT, ih'', Term.subst, if_neg (show x + δ ≠ u + δ by omega)]
        simp only [substShiftBackT, hnot ws hws hmem, Term.subst, ↓reduceIte]
      · exact absurd h' hmem

private theorem substShiftBackT_rename {lo hi δ : Nat} (hDisj : hi ≤ lo + δ)
    (vs : List Nat) (hvs : ∀ w ∈ vs, lo ≤ w ∧ w < hi) (t : Term)
    (ht : ∀ x ∈ t.vars, x < lo ∨ x ∈ vs) :
    substShiftBackT δ vs (renameTermAbove lo δ t) = t := by
  induction t with
  | var x =>
    rcases ht x (by simp [Term.vars]) with hlt | hmem
    · simp only [renameTermAbove, renameVarAbove, hlt, ↓reduceIte]
      exact substShiftBackT_var_lt vs hvs hlt
    · have hxR := hvs x hmem
      have hnlt : ¬(x < lo) := by omega
      simp only [renameTermAbove, renameVarAbove, hnlt, ↓reduceIte]
      exact substShiftBackT_var_mem hDisj vs hvs hmem
  | zero => exact substShiftBackT_zero δ vs
  | succ t ih => simp only [renameTermAbove, substShiftBackT_succ, ih ht]
  | add a b iha ihb =>
    simp only [renameTermAbove, substShiftBackT_add,
      iha (fun x hx => ht x (by simp [Term.vars, hx])),
      ihb (fun x hx => ht x (by simp [Term.vars, hx]))]
  | mul a b iha ihb =>
    simp only [renameTermAbove, substShiftBackT_mul,
      iha (fun x hx => ht x (by simp [Term.vars, hx])),
      ihb (fun x hx => ht x (by simp [Term.vars, hx]))]

private theorem substShiftBack_boundVars (δ : Nat) (vs : List Nat) (f : Form) :
    boundVars (substShiftBack δ vs f) = boundVars f := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [substShiftBack, boundVars_subst, ih]

private theorem substShiftBack_freeVars_sub {lo hi δ : Nat}
    (vs : List Nat) (hvs : ∀ w ∈ vs, lo ≤ w ∧ w < hi) (f : Form) (z : Nat)
    (hz : z ∈ (substShiftBack δ vs f).freeVars) :
    z ∈ f.freeVars ∨ z ∈ vs := by
  induction vs with
  | nil => exact Or.inl hz
  | cons w ws ih =>
    simp only [substShiftBack] at hz
    rcases form_freeVars_subst_sub _ (w + δ) (.var w) hz with ⟨h1, _⟩ | h2
    · rcases ih (fun u hu => hvs u (List.mem_cons_of_mem _ hu)) h1 with hf | hws
      · exact Or.inl hf
      · exact Or.inr (List.mem_cons_of_mem _ hws)
    · simp only [Term.vars, List.mem_singleton] at h2; subst h2
      exact Or.inr List.mem_cons_self

private theorem form_subst_roundtrip (x y : Nat) (f : Form)
    (hBound : ∀ b ∈ boundVars f, b ≠ x ∧ b ≠ y) (hyf : y ∉ f.freeVars) :
    (f.subst x (.var y)).subst y (.var x) = f := by
  have hterm : ∀ t : Term, y ∉ t.vars → (t.subst x (.var y)).subst y (.var x) = t := by
    intro t ht; induction t with
    | var v =>
      have hvy : v ≠ y := fun h => ht (by simp [Term.vars, h])
      simp only [Term.subst]
      by_cases h : v = x
      · subst h; simp [Term.subst]
      · simp [Term.subst, h, hvy]
    | zero => rfl
    | succ t ih => simp [Term.subst, ih ht]
    | add a b iha ihb =>
      simp only [Term.subst, iha (fun h => ht (by simp [Term.vars, h])), ihb (fun h => ht (by simp [Term.vars, h]))]
    | mul a b iha ihb =>
      simp only [Term.subst, iha (fun h => ht (by simp [Term.vars, h])), ihb (fun h => ht (by simp [Term.vars, h]))]
  induction f with
  | eq a b =>
    simp only [Form.subst, hterm a (fun h => hyf (by simp [Form.freeVars, h])), hterm b (fun h => hyf (by simp [Form.freeVars, h]))]
  | lt a b =>
    simp only [Form.subst, hterm a (fun h => hyf (by simp [Form.freeVars, h])), hterm b (fun h => hyf (by simp [Form.freeVars, h]))]
  | neg a ih =>
    simp only [Form.subst, ih (fun z hz => hBound z hz) hyf]
  | imp a b iha ihb =>
    simp only [Form.subst,
      iha (fun z hz => hBound z (by simp [boundVars, hz])) (fun h => hyf (by simp [Form.freeVars, h])),
      ihb (fun z hz => hBound z (by simp [boundVars, hz])) (fun h => hyf (by simp [Form.freeVars, h]))]
  | all v a ih =>
    have hv := hBound v (by simp [boundVars])
    have hya : y ∉ a.freeVars := fun h => hyf (by simp only [Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨h, Ne.symm hv.2⟩)
    simp only [Form.subst, hv.1, hv.2, ↓reduceIte,
      ih (fun z hz => hBound z (by simp [boundVars, hz])) hya]

private theorem renameFormAbove_iff_gen {lo hi δ : Nat} (hDisj : hi ≤ lo + δ) :
    ∀ (f : Form) (vs : List Nat),
    (∀ w ∈ vs, lo ≤ w ∧ w < hi) →
    (∀ z ∈ f.freeVars, z < lo ∨ z ∈ vs) →
    AllBoundIn lo hi f →
    NoShadow f →
    Derives (.iff f (substShiftBack δ vs (renameFormAbove lo δ f)))
  | .eq a b, vs, hvs, hfr, _, _ => by
    have ha : ∀ x ∈ a.vars, x < lo ∨ x ∈ vs := fun x hx => hfr x (by simp [Form.freeVars, hx])
    have hb : ∀ x ∈ b.vars, x < lo ∨ x ∈ vs := fun x hx => hfr x (by simp [Form.freeVars, hx])
    rw [renameFormAbove, substShiftBack_eq, substShiftBackT_rename hDisj vs hvs a ha,
        substShiftBackT_rename hDisj vs hvs b hb]
    exact iffI (Γ := []) assumeHead assumeHead
  | .lt a b, vs, hvs, hfr, _, _ => by
    have ha : ∀ x ∈ a.vars, x < lo ∨ x ∈ vs := fun x hx => hfr x (by simp [Form.freeVars, hx])
    have hb : ∀ x ∈ b.vars, x < lo ∨ x ∈ vs := fun x hx => hfr x (by simp [Form.freeVars, hx])
    rw [renameFormAbove, substShiftBack_lt, substShiftBackT_rename hDisj vs hvs a ha,
        substShiftBackT_rename hDisj vs hvs b hb]
    exact iffI (Γ := []) assumeHead assumeHead
  | .neg a, vs, hvs, hfr, hbd, hns => by
    have iha := renameFormAbove_iff_gen hDisj a vs hvs hfr hbd hns
    rw [renameFormAbove, substShiftBack_neg]
    exact iffI (Γ := []) (negI (negE (weakHead assumeHead) (iffER (ofDerives iha) assumeHead)))
      (negI (negE (weakHead assumeHead) (iffEL (ofDerives iha) assumeHead)))
  | .imp a b, vs, hvs, hfr, hbd, hns => by
    have iha := renameFormAbove_iff_gen hDisj a vs hvs (fun z hz => hfr z (by simp [Form.freeVars, hz]))
      (fun z hz => hbd z (by simp [boundVars, hz])) hns.1
    have ihb := renameFormAbove_iff_gen hDisj b vs hvs (fun z hz => hfr z (by simp [Form.freeVars, hz]))
      (fun z hz => hbd z (by simp [boundVars, hz])) hns.2
    rw [renameFormAbove, substShiftBack_imp]
    refine iffI (Γ := []) (impI ?_) (impI ?_)
    · exact iffEL (ofDerives ihb) (impE (weakHead assumeHead) (iffER (ofDerives iha) assumeHead))
    · exact iffER (ofDerives ihb) (impE (weakHead assumeHead) (iffEL (ofDerives iha) assumeHead))
  | .all v a, vs, hvs, hfr, hbd, hns => by
    have hvR : lo ≤ v ∧ v < hi := hbd v (by simp [boundVars])
    have hBdA : AllBoundIn lo hi a := fun z hz => hbd z (by simp [boundVars, hz])
    have hnlt : ¬(v < lo) := by omega
    rw [renameFormAbove, renameVarAbove, if_neg hnlt, substShiftBack_all_eq_filter]
    let vs' : List Nat := vs.filter (· != v)
    let B : Form := substShiftBack δ vs' (renameFormAbove lo δ a)
    have hvs' : ∀ w ∈ vs', lo ≤ w ∧ w < hi := fun w hw => hvs w (List.mem_filter.mp hw).1
    have hvs1 : ∀ w ∈ v :: vs', lo ≤ w ∧ w < hi := fun w hw => by
      rcases List.mem_cons.mp hw with rfl | h'
      · exact hvR
      · exact hvs' w h'
    have hfrA : ∀ z ∈ a.freeVars, z < lo ∨ z ∈ v :: vs' := fun z hz => by
      by_cases hzv : z = v
      · exact Or.inr (hzv ▸ List.mem_cons_self)
      · rcases hfr z (by simp [Form.freeVars, hz, hzv]) with hlt | hmem
        · exact Or.inl hlt
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hmem, bne_iff_ne.mpr hzv⟩))
    have hIH : Derives (.iff a (B.subst (v + δ) (.var v))) :=
      renameFormAbove_iff_gen hDisj a (v :: vs') hvs1 hfrA hBdA hns.2
    have hBdB : AllBoundIn (lo + δ) (hi + δ) B := fun z hz => by
      rw [substShiftBack_boundVars, renameFormAbove_boundVars] at hz
      rcases hz with ⟨w, hw, rfl⟩
      have hwR := hBdA w hw
      have hwn : ¬(w < lo) := by omega
      simp only [renameVarAbove, hwn, ↓reduceIte]; omega
    have hvdNotBdB : v + δ ∉ boundVars B := fun hm => by
      rw [substShiftBack_boundVars, renameFormAbove_boundVars] at hm
      rcases hm with ⟨w, hw, heq⟩
      have hwR := hBdA w hw
      have hwn : ¬(w < lo) := by omega
      simp only [renameVarAbove, hwn, ↓reduceIte] at heq
      exact hns.1 ((show w = v by omega) ▸ hw)
    have hvNotB : v ∉ B.freeVars := fun hm => by
      rcases substShiftBack_freeVars_sub vs' hvs' _ v hm with h1 | h2
      · rw [renameFormAbove_freeVars] at h1
        rcases h1 with ⟨w, _, heq⟩
        unfold renameVarAbove at heq; split at heq <;> omega
      · have := (List.mem_filter.mp h2).2; simp at this
    have hvdNotA : v + δ ∉ (Form.all v a).freeVars := fun hm => by
      rcases hfr (v + δ) hm with hlt | hmem
      · omega
      · have := hvs (v + δ) hmem; omega
    have hSafeA : SafeSubst v (.var (v + δ)) a :=
      safe_of_not_bound fun w hw hm => by
        simp only [Term.vars, List.mem_singleton] at hm
        have := hBdA w hw; omega
    have hSafeB1 : SafeSubst (v + δ) (.var v) B :=
      safe_of_not_bound fun w hw hm => by
        simp only [Term.vars, List.mem_singleton] at hm
        have := hBdB w hw; omega
    have hSafeB2 : SafeSubst v (.var (v + δ)) (B.subst (v + δ) (.var v)) :=
      safe_of_not_bound fun w hw hm => by
        rw [boundVars_subst] at hw
        simp only [Term.vars, List.mem_singleton] at hm
        exact hvdNotBdB (hm ▸ hw)
    have hRT : (B.subst (v + δ) (.var v)).subst v (.var (v + δ)) = B :=
      form_subst_roundtrip (v + δ) v B (fun b hb => ⟨fun h => hvdNotBdB (h ▸ hb), by have := hBdB b hb; omega⟩) hvNotB
    refine iffI (Γ := []) ?_ ?_
    · refine allI (v + δ) (freshInCtx_cons hvdNotA (freshInCtx_nil _)) ?_
      have hInst := allE v (.var (v + δ)) (.imp a (B.subst (v + δ) (.var v))) ⟨hSafeA, hSafeB2⟩
        (allI v (freshInCtx_nil _) (andEL hIH))
      simp only [Form.subst, hRT] at hInst
      exact impE (ofDerives hInst) (allE v (.var (v + δ)) a hSafeA assumeHead)
    · refine allI v (freshInCtx_cons (not_mem_freeVars_all (Or.inr hvNotB)) (freshInCtx_nil _)) ?_
      exact iffER (ofDerives hIH) (allE (v + δ) (.var v) B hSafeB1 assumeHead)

/-- Generic bound-variable alpha-equivalence: if all free vars of `f` are `< lo`, all bound
    vars are in `[lo, hi)` with no shadowing, and `hi ≤ lo + δ`, then `PA ⊢ f ↔ renameFormAbove lo δ f`. -/
theorem renameFormAbove_iff {lo hi δ : Nat} (f : Form)
    (hFree : AllFreeBelow lo f) (hBd : AllBoundIn lo hi f) (hNs : NoShadow f) (hDisj : hi ≤ lo + δ) :
    Derives (.iff f (renameFormAbove lo δ f)) :=
  renameFormAbove_iff_gen hDisj f [] (fun _ h => by cases h) (fun z hz => Or.inl (hFree z hz)) hBd hNs

theorem renameFormAbove_substVars_0_10 (f : Form)
    (hFree : AllFreeBelow 11 f) (hBd : AllBoundIn 11 22 f) :
    substVars [830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (renameFormAbove 0 830 f) =
      renameFormAbove 11 830 f := by
  have hT : ∀ t : Term, (∀ x ∈ t.vars, x < 22) →
      substShiftBackT 830 [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] (renameTermAbove 0 830 t) =
        renameTermAbove 11 830 t := by
    intro t ht; induction t with
    | var x =>
      have hx : x < 22 := ht x (by simp [Term.vars])
      simp only [renameTermAbove, renameVarAbove, Nat.not_lt_zero, ↓reduceIte]
      by_cases h11 : x < 11
      · simp only [h11, ↓reduceIte]
        have hmem : x ∈ ([10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] : List Nat) := by simp; omega
        exact substShiftBackT_var_mem (lo := 0) (hi := 11) (by omega)
          [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] (by intro w hw; simp at hw; omega) hmem
      · simp only [h11, ↓reduceIte]
        have hnot : ∀ (ls : List Nat), (∀ w ∈ ls, w < 11) →
            substShiftBackT 830 ls (.var (x + 830)) = .var (x + 830) := by
          intro ls; induction ls with
          | nil => intro _; rfl
          | cons u us ih =>
            intro hus
            have hu : u < 11 := hus u List.mem_cons_self
            have ih' := ih (fun y hy => hus y (List.mem_cons_of_mem _ hy))
            simp only [substShiftBackT, ih', Term.subst, if_neg (show x + 830 ≠ u + 830 by omega)]
        exact hnot _ (by intro w hw; simp at hw; omega)
    | zero => exact substShiftBackT_zero 830 _
    | succ t ih => simp only [renameTermAbove, substShiftBackT_succ, ih ht]
    | add a b iha ihb =>
      simp only [renameTermAbove, substShiftBackT_add,
        iha (fun x hx => ht x (by simp [Term.vars, hx])),
        ihb (fun x hx => ht x (by simp [Term.vars, hx]))]
    | mul a b iha ihb =>
      simp only [renameTermAbove, substShiftBackT_mul,
        iha (fun x hx => ht x (by simp [Term.vars, hx])),
        ihb (fun x hx => ht x (by simp [Term.vars, hx]))]
  have hF : ∀ g : Form, AllFreeBelow 22 g → AllBoundIn 11 22 g →
      substShiftBack 830 [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] (renameFormAbove 0 830 g) =
        renameFormAbove 11 830 g := by
    intro g; induction g with
    | eq a b =>
      intro hfr _
      rw [renameFormAbove, renameFormAbove, substShiftBack_eq,
        hT a (fun x hx => hfr x (by simp [Form.freeVars, hx])),
        hT b (fun x hx => hfr x (by simp [Form.freeVars, hx]))]
    | lt a b =>
      intro hfr _
      rw [renameFormAbove, renameFormAbove, substShiftBack_lt,
        hT a (fun x hx => hfr x (by simp [Form.freeVars, hx])),
        hT b (fun x hx => hfr x (by simp [Form.freeVars, hx]))]
    | neg a ih =>
      intro hfr hbd
      rw [renameFormAbove, renameFormAbove, substShiftBack_neg, ih hfr hbd]
    | imp a b iha ihb =>
      intro hfr hbd
      rw [renameFormAbove, renameFormAbove, substShiftBack_imp,
        iha (fun x hx => hfr x (by simp [Form.freeVars, hx])) (fun x hx => hbd x (by simp [boundVars, hx])),
        ihb (fun x hx => hfr x (by simp [Form.freeVars, hx])) (fun x hx => hbd x (by simp [boundVars, hx]))]
    | all v a ih =>
      intro hfr hbd
      have hvR := hbd v (by simp [boundVars])
      have hv11 : ¬(v < 11) := by omega
      have hfilt : ([10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] : List Nat).filter (· != v) =
          [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] := by
        refine List.filter_eq_self.mpr fun w hw => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        exact bne_iff_ne.mpr (by omega)
      have hfrA : AllFreeBelow 22 a := fun x hx => by
        by_cases hxv : x = v
        · omega
        · exact hfr x (by simp [Form.freeVars, hx, hxv])
      rw [renameFormAbove, renameFormAbove, renameVarAbove, renameVarAbove,
        if_neg (Nat.not_lt_zero v), if_neg hv11, substShiftBack_all_eq_filter, hfilt,
        ih hfrA (fun x hx => hbd x (by simp [boundVars, hx]))]
  have hEq : substVars [830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (renameFormAbove 0 830 f) =
      substShiftBack 830 [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] (renameFormAbove 0 830 f) := rfl
  rw [hEq]
  exact hF f (allFreeBelow_mono (by omega) hFree) hBd

/-! ### `allRows_boundIn_11_22`, `allRowsHi`, `allRows830`, `railBound830` -/

private theorem conjList_boundIn {lo hi : Nat} : ∀ (L : List Form),
    (∀ f ∈ L, AllBoundIn lo hi f) → AllBoundIn lo hi (conjList L)
  | [], _ => allBoundIn_eq lo hi .zero .zero
  | [a], h => h a List.mem_cons_self
  | a :: b :: bs, h =>
    allBoundIn_and (h a List.mem_cons_self)
      (conjList_boundIn (b :: bs) (fun f hf => h f (List.mem_cons_of_mem _ hf)))

private theorem disjList_boundIn {lo hi : Nat} : ∀ (L : List Form),
    (∀ f ∈ L, AllBoundIn lo hi f) → AllBoundIn lo hi (disjList L)
  | [], _ => allBoundIn_neg (allBoundIn_eq lo hi .zero .zero)
  | [a], h => h a List.mem_cons_self
  | a :: b :: bs, h =>
    allBoundIn_or (h a List.mem_cons_self)
      (disjList_boundIn (b :: bs) (fun f hf => h f (List.mem_cons_of_mem _ hf)))

private theorem slot_boundIn_11_22 (j : Nat) (i a : Term) : AllBoundIn 11 22 (slot j i a) :=
  allBoundIn_and (allBoundIn_lt 11 22 _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt 11 22 _ _) (allBoundIn_eq 11 22 _ _)))

private theorem row_boundIn_11_22 (i : Term) (g : Goal) : AllBoundIn 11 22 (row i g) := by
  refine conjList_boundIn _ fun f hf => ?_
  rcases List.mem_cons.mp hf with rfl | hm
  · exact slot_boundIn_11_22 0 i _
  · rcases List.mem_map.mp hm with ⟨⟨arg, j⟩, _, rfl⟩
    exact slot_boundIn_11_22 (j + 1) i _

private theorem shiftTest_boundIn_11_22 (t : Test) : AllBoundIn 11 22 (shiftTest t) := by
  cases t with
  | neq _ _ => exact allBoundIn_neg (allBoundIn_eq 11 22 _ _)

private theorem conjList_noShadow : ∀ (L : List Form), (∀ f ∈ L, NoShadow f) → NoShadow (conjList L)
  | [], _ => trivial
  | [a], h => h a List.mem_cons_self
  | a :: b :: bs, h =>
    noShadow_and (h a List.mem_cons_self) (conjList_noShadow (b :: bs) (fun f hf => h f (List.mem_cons_of_mem _ hf)))

private theorem disjList_noShadow : ∀ (L : List Form), (∀ f ∈ L, NoShadow f) → NoShadow (disjList L)
  | [], _ => trivial
  | [a], h => h a List.mem_cons_self
  | a :: b :: bs, h =>
    noShadow_or (h a List.mem_cons_self) (disjList_noShadow (b :: bs) (fun f hf => h f (List.mem_cons_of_mem _ hf)))

private theorem slot_boundIn_21_22 (j : Nat) (i a : Term) : AllBoundIn 21 22 (slot j i a) :=
  allBoundIn_and (allBoundIn_lt 21 22 _ _)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt 21 22 _ _) (allBoundIn_eq 21 22 _ _)))

private theorem slot_noShadow (j : Nat) (i a : Term) : NoShadow (slot j i a) :=
  noShadow_and trivial (noShadow_ex (by simp [Form.and, boundVars]) (noShadow_and trivial trivial))

private theorem row_boundIn_21_22 (i : Term) (g : Goal) : AllBoundIn 21 22 (row i g) := by
  refine conjList_boundIn _ fun f hf => ?_
  rcases List.mem_cons.mp hf with rfl | hm
  · exact slot_boundIn_21_22 0 i _
  · rcases List.mem_map.mp hm with ⟨⟨arg, j⟩, _, rfl⟩
    exact slot_boundIn_21_22 (j + 1) i _

private theorem row_noShadow (i : Term) (g : Goal) : NoShadow (row i g) := by
  refine conjList_noShadow _ fun f hf => ?_
  rcases List.mem_cons.mp hf with rfl | hm
  · exact slot_noShadow 0 i _
  · rcases List.mem_map.mp hm with ⟨⟨arg, j⟩, _, rfl⟩
    exact slot_noShadow (j + 1) i _

private theorem clauseAt_boundIn_12_22 (c : Clause) : AllBoundIn 12 22 (clauseAt c) := by
  have hBody : AllBoundIn 20 22
      (conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise))) := by
    refine conjList_boundIn _ fun f hf => ?_
    rcases List.mem_cons.mp hf with rfl | hm
    · exact allBoundIn_mono (by omega) (by omega) (row_boundIn_21_22 (.var 11) c.head)
    · rcases List.mem_append.mp hm with ht | hp
      · rcases List.mem_map.mp ht with ⟨t, _, rfl⟩
        cases t with
        | neq _ _ => exact allBoundIn_neg (allBoundIn_eq 20 22 _ _)
      · rcases List.mem_map.mp hp with ⟨g, _, rfl⟩
        exact allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (allBoundIn_lt 20 22 _ _) (allBoundIn_mono (by omega) (by omega) (row_boundIn_21_22 (.var 20) g)))
  have hFold : ∀ (ls : List Nat) (f : Form), (∀ k ∈ ls, k < 8) → AllBoundIn 12 22 f →
      AllBoundIn 12 22 (ls.foldr (fun j acc => Form.ex (12 + j) acc) f) := by
    intro ls; induction ls with
    | nil => intro f _ hf; exact hf
    | cons k ks ih =>
      intro f hks hf
      have hk := hks k List.mem_cons_self
      exact allBoundIn_ex (by omega) (by omega)
        (ih f (fun m hm => hks m (List.mem_cons_of_mem _ hm)) hf)
  exact hFold (List.range 8) _ (fun k hk => List.mem_range.mp hk) (allBoundIn_mono (by omega) (by omega) hBody)

private theorem clauseAt_noShadow (c : Clause) : NoShadow (clauseAt c) := by
  have hBodyB : AllBoundIn 20 22
      (conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise))) := by
    refine conjList_boundIn _ fun f hf => ?_
    rcases List.mem_cons.mp hf with rfl | hm
    · exact allBoundIn_mono (by omega) (by omega) (row_boundIn_21_22 (.var 11) c.head)
    · rcases List.mem_append.mp hm with ht | hp
      · rcases List.mem_map.mp ht with ⟨t, _, rfl⟩
        cases t with
        | neq _ _ => exact allBoundIn_neg (allBoundIn_eq 20 22 _ _)
      · rcases List.mem_map.mp hp with ⟨g, _, rfl⟩
        exact allBoundIn_ex (by omega) (by omega)
          (allBoundIn_and (allBoundIn_lt 20 22 _ _) (allBoundIn_mono (by omega) (by omega) (row_boundIn_21_22 (.var 20) g)))
  have hBodyNS : NoShadow (conjList (row (.var 11) c.head :: (c.tests.map shiftTest ++ c.premises.map premise))) := by
    refine conjList_noShadow _ fun f hf => ?_
    rcases List.mem_cons.mp hf with rfl | hm
    · exact row_noShadow (.var 11) c.head
    · rcases List.mem_append.mp hm with ht | hp
      · rcases List.mem_map.mp ht with ⟨t, _, rfl⟩
        cases t <;> trivial
      · rcases List.mem_map.mp hp with ⟨g, _, rfl⟩
        exact noShadow_ex (fun hm => by
          have := allBoundIn_and (allBoundIn_lt 21 22 _ _) (row_boundIn_21_22 (.var 20) g) 20 hm; omega)
          (noShadow_and trivial (row_noShadow (.var 20) g))
  have hFold : ∀ (ls : List Nat) (f : Form),
      (∀ m ∈ ls, m < 8) → ls.Nodup → AllBoundIn 20 22 f → NoShadow f →
      NoShadow (ls.foldr (fun j acc => Form.ex (12 + j) acc) f) := by
    intro ls; induction ls with
    | nil => intro f _ _ _ hns; exact hns
    | cons j js ih =>
      intro f hls hnd hb hns
      rcases List.nodup_cons.mp hnd with ⟨hjNot, hnd'⟩
      have hj := hls j List.mem_cons_self
      refine noShadow_ex (fun hm => ?_) (ih f (fun m hm => hls m (List.mem_cons_of_mem _ hm)) hnd' hb hns)
      have hBv : ∀ (ms : List Nat) (g : Form) (z : Nat),
          z ∈ boundVars (ms.foldr (fun j acc => Form.ex (12 + j) acc) g) →
          (∃ m ∈ ms, z = 12 + m) ∨ z ∈ boundVars g := by
        intro ms; induction ms with
        | nil => intro g z hz; exact Or.inr hz
        | cons a as iha =>
          intro g z hz
          simp only [List.foldr, Form.ex, boundVars, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact Or.inl ⟨a, List.mem_cons_self, rfl⟩
          · rcases iha g z hz' with ⟨m, hm, rfl⟩ | hg
            · exact Or.inl ⟨m, List.mem_cons_of_mem _ hm, rfl⟩
            · exact Or.inr hg
      rcases hBv js f (12 + j) hm with ⟨m, hm, heq⟩ | hg
      · exact hjNot ((show j = m by omega) ▸ hm)
      · have := hb (12 + j) hg; omega
  exact hFold (List.range 8) _ (fun m hm => List.mem_range.mp hm) (List.nodup_range) hBodyB hBodyNS

theorem allRows_boundIn_11_22 : AllBoundIn 11 22 allRows :=
  allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_lt 11 22 _ _)
    (disjList_boundIn _ fun f hf => by
      rcases List.mem_map.mp hf with ⟨c, _, rfl⟩
      exact allBoundIn_mono (by omega) (by omega) (clauseAt_boundIn_12_22 c)))

theorem allRows_noShadow : NoShadow allRows := by
  have hBodyB : AllBoundIn 12 22 (disjList (clauses.map clauseAt)) :=
    disjList_boundIn _ fun f hf => by
      rcases List.mem_map.mp hf with ⟨c, _, rfl⟩
      exact clauseAt_boundIn_12_22 c
  exact noShadow_of_boundIn_step (allBoundIn_imp (allBoundIn_lt 12 22 _ _) hBodyB) (Or.inl (by omega))
    ⟨trivial, disjList_noShadow _ fun f hf => by
      rcases List.mem_map.mp hf with ⟨c, _, rfl⟩
      exact clauseAt_noShadow c⟩

def allRowsHi : Form := renameFormAbove 11 830 allRows
def allRows830 : Form := renameFormAbove 0 830 allRows
def railBound830 : Term := renameTermAbove 0 830 railBound

theorem allRows_iff_allRowsHi : Derives (.iff allRows allRowsHi) :=
  renameFormAbove_iff allRows allRows_freeBelow allRows_boundIn_11_22 allRows_noShadow (by omega)

theorem allRows830_substVars :
    substVars [830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840]
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] allRows830 = allRowsHi :=
  renameFormAbove_substVars_0_10 allRows allRows_freeBelow allRows_boundIn_11_22

theorem allRows830_boundIn : AllBoundIn 800 906 allRows830 := fun z hz => by
  rw [allRows830, renameFormAbove_boundVars] at hz
  rcases hz with ⟨v, hv, rfl⟩
  have := allRows_boundIn_11_22 v hv
  simp only [renameVarAbove, Nat.not_lt_zero, ↓reduceIte]; omega

theorem allRows830_freeVars (z : Nat) (hz : z ∈ allRows830.freeVars) : 830 ≤ z ∧ z < 841 := by
  rw [allRows830, renameFormAbove_freeVars] at hz
  rcases hz with ⟨v, hv, rfl⟩
  have := allRows_freeBelow v hv
  simp only [renameVarAbove, Nat.not_lt_zero, ↓reduceIte]; omega

theorem allRows830_subst_outside {z : Nat} (hz : z < 830 ∨ 841 ≤ z) (s : Term) :
    allRows830.subst z s = allRows830 :=
  ND.form_subst_of_not_free allRows830 z s (fun hm => by have := allRows830_freeVars z hm; omega)

theorem railBound830_vars (z : Nat) (hz : z ∈ railBound830.vars) : 830 ≤ z ∧ z < 841 := by
  rw [railBound830, renameTermAbove_vars] at hz
  rcases hz with ⟨v, hv, rfl⟩
  have := termBelow_railBound v hv
  simp only [renameVarAbove, Nat.not_lt_zero, ↓reduceIte]; omega

theorem railBound830_subst_outside {z : Nat} (hz : z < 830 ∨ 841 ≤ z) (s : Term) :
    railBound830.subst z s = railBound830 :=
  term_subst_of_not_free railBound830 z s (fun hm => by have := railBound830_vars z hm; omega)

theorem railBound830_substVars :
    substShiftBackT 830 [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] railBound830 = railBound :=
  substShiftBackT_rename (lo := 0) (hi := 11) (by omega)
    [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] (by intro w hw; simp at hw; omega) railBound
    (fun x hx => Or.inr (by have := termBelow_railBound x hx; simp; omega))

/-! ## 2. `gPRowAt`, `tuple11T`, `capOf`, and `CtxRowCap` -/

def capOf (rb : Term) : Term := .add (.mul (.num 16) rb) (.num 32)

theorem termBelow_capOf {N : Nat} {rb : Term} (h : TermBelow N rb) : TermBelow N (capOf rb) :=
  termBelow_add (termBelow_mul (termBelow_num N 16) h) (termBelow_num N 32)

theorem capOf_subst (rb : Term) (z : Nat) (s : Term) :
    (capOf rb).subst z s = capOf (rb.subst z s) := by
  simp [capOf, Term.subst]

def tuple11T (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Term) : Term :=
  pairT v0 (pairT (pairT v1 v2) (pairT (pairT v3 v4) (pairT (pairT v5 v6) (pairT (pairT v7 v8) (pairT v9 v10)))))

theorem termBelow_tuple11T {N : Nat} {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Term}
    (h0 : TermBelow N v0) (h1 : TermBelow N v1) (h2 : TermBelow N v2) (h3 : TermBelow N v3)
    (h4 : TermBelow N v4) (h5 : TermBelow N v5) (h6 : TermBelow N v6) (h7 : TermBelow N v7)
    (h8 : TermBelow N v8) (h9 : TermBelow N v9) (h10 : TermBelow N v10) :
    TermBelow N (tuple11T v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10) :=
  termBelow_pairT h0 (termBelow_pairT (termBelow_pairT h1 h2) (termBelow_pairT (termBelow_pairT h3 h4)
    (termBelow_pairT (termBelow_pairT h5 h6) (termBelow_pairT (termBelow_pairT h7 h8) (termBelow_pairT h9 h10)))))

theorem tuple11T_subst (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 : Term) (z : Nat) (s : Term) :
    (tuple11T v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10).subst z s =
      tuple11T (v0.subst z s) (v1.subst z s) (v2.subst z s) (v3.subst z s) (v4.subst z s)
        (v5.subst z s) (v6.subst z s) (v7.subst z s) (v8.subst z s) (v9.subst z s) (v10.subst z s) := by
  simp only [tuple11T, Code.pairT_subst]

theorem betaAt_21_iff_851 {Γ : List Form} {b c i a : Term}
    (hb : TermBelow 800 b) (hc : TermBelow 800 c) (hi : TermBelow 800 i) (ha : TermBelow 800 a)
    (hb21 : 21 ∉ b.vars) (hc21 : 21 ∉ c.vars) (hi21 : 21 ∉ i.vars) (ha21 : 21 ∉ a.vars) :
    Prov Γ (.iff (betaAt 21 b c i a) (betaAt 851 b c i a)) := by
  have hBase : Derives (.iff (betaAt 21 (.var 0) (.var 1) (.var 2) (.var 3))
      (betaAt 851 (.var 0) (.var 1) (.var 2) (.var 3))) :=
    renameFormAbove_iff (lo := 21) (hi := 22) (δ := 830)
      (betaAt 21 (.var 0) (.var 1) (.var 2) (.var 3))
      (fun z hz => by
        rcases betaAt_freeVars (q := 21) (b := .var 0) (c := .var 1) (i := .var 2) (v := .var 3) hz with h1 | h1 | h1 | h1 <;>
        (simp only [Term.vars, List.mem_singleton] at h1; omega))
      (allBoundIn_and (allBoundIn_lt 21 22 _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt 21 22 _ _) (allBoundIn_eq 21 22 _ _))))
      (noShadow_and trivial (noShadow_ex (by simp [Form.and, boundVars]) (noShadow_and trivial trivial)))
      (by omega)
  have hB : ∀ x0 x1 x2 x3 : Term,
      ∀ y ∈ boundVars (.iff (betaAt 21 x0 x1 x2 x3) (betaAt 851 x0 x1 x2 x3)), y = 21 ∨ y = 851 := fun _ _ _ _ y hy => by
    simp only [Form.iff, Form.and, betaAt, TMLibPA.CertifiedArithmetic.boundedSlot, Form.bEx, Form.ex, boundVars,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at hy
    rcases hy with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr h
    · exact Or.inl h
  have hAll : Derives (.all 906 (.all 907 (.all 908 (.all 909
      (.iff (betaAt 21 (.var 906) (.var 907) (.var 908) (.var 909))
            (betaAt 851 (.var 906) (.var 907) (.var 908) (.var 909))))))) := by
    have h0 : Prov [] (.all 0 (.all 1 (.all 2 (.all 3
        (.iff (betaAt 21 (.var 0) (.var 1) (.var 2) (.var 3))
              (betaAt 851 (.var 0) (.var 1) (.var 2) (.var 3))))))) :=
      allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) hBase)))
    have hSafe9 : ∀ x v (f : Form), (∀ y ∈ boundVars f, y = 21 ∨ y = 851 ∨ y < 10) → 900 ≤ v → SafeSubst x (.var v) f :=
      fun _ _ _ hb hv => safe_of_not_bound fun w hw hm => by
        simp only [Term.vars, List.mem_singleton] at hm; subst hm; rcases hb w hw with rfl | rfl | h <;> omega
    have h1 := allE 0 (.var 906) _ (hSafe9 0 906 _ (fun y hy => by
      simp only [boundVars, List.mem_cons] at hy
      rcases hy with rfl | rfl | rfl | h; exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega))
      rcases hB _ _ _ _ y h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) (by omega)) h0
    simp (disch := omega) only [form_subst_all_ne, form_subst_iff, betaAt_subst (x := 0) (qVar := 21) (by omega),
      betaAt_subst (x := 0) (qVar := 851) (by omega), Term.subst, ↓reduceIte, if_neg] at h1
    have h2 := allE 1 (.var 907) _ (hSafe9 1 907 _ (fun y hy => by
      simp only [boundVars, List.mem_cons] at hy
      rcases hy with rfl | rfl | h; exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega))
      rcases hB _ _ _ _ y h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) (by omega)) h1
    simp (disch := omega) only [form_subst_all_ne, form_subst_iff, betaAt_subst (x := 1) (qVar := 21) (by omega),
      betaAt_subst (x := 1) (qVar := 851) (by omega), Term.subst, ↓reduceIte, if_neg] at h2
    have h3 := allE 2 (.var 908) _ (hSafe9 2 908 _ (fun y hy => by
      simp only [boundVars, List.mem_cons] at hy
      rcases hy with rfl | h; exact Or.inr (Or.inr (by omega))
      rcases hB _ _ _ _ y h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) (by omega)) h2
    simp (disch := omega) only [form_subst_all_ne, form_subst_iff, betaAt_subst (x := 2) (qVar := 21) (by omega),
      betaAt_subst (x := 2) (qVar := 851) (by omega), Term.subst, ↓reduceIte, if_neg] at h3
    have h4 := allE 3 (.var 909) _ (hSafe9 3 909 _ (fun y hy => by
      rcases hB _ _ _ _ y hy with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) (by omega)) h3
    simp (disch := omega) only [form_subst_iff, betaAt_subst (x := 3) (qVar := 21) (by omega),
      betaAt_subst (x := 3) (qVar := 851) (by omega), Term.subst, ↓reduceIte, if_neg] at h4
    exact allI 906 (freshInCtx_nil _) (allI 907 (freshInCtx_nil _) (allI 908 (freshInCtx_nil _) (allI 909 (freshInCtx_nil _) h4)))
  have hSafeT : ∀ x (t : Term) (f : Form), (∀ y ∈ boundVars f, y = 21 ∨ y = 851 ∨ 906 ≤ y) →
      TermBelow 800 t → 21 ∉ t.vars → SafeSubst x t f :=
    fun _ _ _ hbf ht h21 => safe_of_not_bound fun w hw hm => by
      rcases hbf w hw with rfl | rfl | hge
      · exact h21 hm
      · have := ht 851 hm; omega
      · have := ht w hm; omega
  have e1 := allE 906 b _ (hSafeT 906 b _ (fun y hy => by
    simp only [boundVars, List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | h; exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega))
    rcases hB _ _ _ _ y h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) hb hb21) (ofDerives (Γ := Γ) hAll)
  simp (disch := omega) only [form_subst_all_ne, form_subst_iff, betaAt_subst (x := 906) (qVar := 21) (by omega),
    betaAt_subst (x := 906) (qVar := 851) (by omega), Term.subst, ↓reduceIte, if_neg] at e1
  have e2 := allE 907 c _ (hSafeT 907 c _ (fun y hy => by
    simp only [boundVars, List.mem_cons] at hy
    rcases hy with rfl | rfl | h; exact Or.inr (Or.inr (by omega)); exact Or.inr (Or.inr (by omega))
    rcases hB _ _ _ _ y h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) hc hc21) e1
  simp (disch := omega) only [form_subst_all_ne, form_subst_iff, betaAt_subst (x := 907) (qVar := 21) (by omega),
    betaAt_subst (x := 907) (qVar := 851) (by omega), Term.subst, ↓reduceIte, if_neg, tb_sub_800 hb] at e2
  have e3 := allE 908 i _ (hSafeT 908 i _ (fun y hy => by
    simp only [boundVars, List.mem_cons] at hy
    rcases hy with rfl | h; exact Or.inr (Or.inr (by omega))
    rcases hB _ _ _ _ y h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) hi hi21) e2
  simp (disch := omega) only [form_subst_all_ne, form_subst_iff, betaAt_subst (x := 908) (qVar := 21) (by omega),
    betaAt_subst (x := 908) (qVar := 851) (by omega), Term.subst, ↓reduceIte, if_neg, tb_sub_800 hb, tb_sub_800 hc] at e3
  have e4 := allE 909 a _ (hSafeT 909 a _ (fun y hy => by
    rcases hB _ _ _ _ y hy with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)) ha ha21) e3
  simp (disch := omega) only [form_subst_iff, betaAt_subst (x := 909) (qVar := 21) (by omega),
    betaAt_subst (x := 909) (qVar := 851) (by omega), Term.subst, ↓reduceIte, tb_sub_800 hb, tb_sub_800 hc, tb_sub_800 hi] at e4
  exact e4

def gPRowAt (b0 c0 b1 c1 i p : Term) : Form :=
  .and (betaAt 851 b0 c0 i (.num 8)) (betaAt 851 b1 c1 i p)

theorem gPRowAt_boundIn (b0 c0 b1 c1 i p : Term) : AllBoundIn 800 906 (gPRowAt b0 c0 b1 c1 i p) :=
  allBoundIn_and
    (allBoundIn_and (allBoundIn_lt 800 906 _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt 800 906 _ _) (allBoundIn_eq 800 906 _ _))))
    (allBoundIn_and (allBoundIn_lt 800 906 _ _) (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_lt 800 906 _ _) (allBoundIn_eq 800 906 _ _))))

theorem gPRowAt_subst {z : Nat} (hz : z ≠ 851) (b0 c0 b1 c1 i p s : Term) :
    (gPRowAt b0 c0 b1 c1 i p).subst z s =
      gPRowAt (b0.subst z s) (c0.subst z s) (b1.subst z s) (c1.subst z s) (i.subst z s) (p.subst z s) := by
  simp only [gPRowAt, form_subst_and, betaAt_subst (Ne.symm hz), ND.term_subst_num]

theorem gPRowAt_freeVars (b0 c0 b1 c1 i p : Term) (z : Nat) (hz : z ∈ (gPRowAt b0 c0 b1 c1 i p).freeVars) :
    z ∈ b0.vars ∨ z ∈ c0.vars ∨ z ∈ b1.vars ∨ z ∈ c1.vars ∨ z ∈ i.vars ∨ z ∈ p.vars := by
  rcases (mem_freeVars_and _ _).mp hz with h1 | h2
  · rcases betaAt_freeVars h1 with hb | hc | hi | hn
    · exact Or.inl hb
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
    · rw [term_vars_num] at hn; cases hn
  · rcases betaAt_freeVars h2 with hb | hc | hi | hp
    · exact Or.inr (Or.inr (Or.inl hb))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))

theorem gPRowAt_to_gPRow {Γ : List Form} {i p : Term}
    (hi : TermBelow 800 i) (hp : TermBelow 800 p) (hi21 : 21 ∉ i.vars) (hp21 : 21 ∉ p.vars)
    (h : Prov Γ (gPRowAt (.var 1) (.var 2) (.var 3) (.var 4) i p)) : Prov Γ (gPRow i p) := by
  have h1 := betaAt_21_iff_851 (Γ := Γ) (tbV8 1) (tbV8 2) hi (termBelow_num 800 8)
    (by simp [Term.vars]) (by simp [Term.vars]) hi21 (by rw [term_vars_num]; simp)
  have h2 := betaAt_21_iff_851 (Γ := Γ) (tbV8 3) (tbV8 4) hi hp
    (by simp [Term.vars]) (by simp [Term.vars]) hi21 hp21
  exact andI (impE (andER h1) (andEL h)) (impE (andER h2) (andER h))

theorem gPRow_to_gPRowAt {Γ : List Form} {i p : Term}
    (hi : TermBelow 800 i) (hp : TermBelow 800 p) (hi21 : 21 ∉ i.vars) (hp21 : 21 ∉ p.vars)
    (h : Prov Γ (gPRow i p)) : Prov Γ (gPRowAt (.var 1) (.var 2) (.var 3) (.var 4) i p) := by
  have h1 := betaAt_21_iff_851 (Γ := Γ) (tbV8 1) (tbV8 2) hi (termBelow_num 800 8)
    (by simp [Term.vars]) (by simp [Term.vars]) hi21 (by rw [term_vars_num]; simp)
  have h2 := betaAt_21_iff_851 (Γ := Γ) (tbV8 3) (tbV8 4) hi hp
    (by simp [Term.vars]) (by simp [Term.vars]) hi21 hp21
  exact andI (impE (andEL h1) (andEL h)) (impE (andEL h2) (andER h))

def ctxVars : List Nat := [830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 852]

/-- Encodes that `p = pairT (tuple11T v0..v10) cap`, `cap = capOf railBound`, `cap ≤ r`,
    `i < S v0`, `gPRow i p_o`, and `allRows` — with all binders strictly in `[830, 853)`. -/
def CtxRowCap (p i p_o r : Term) : Form :=
  exList ctxVars
    (.and (.eq p (pairT (tuple11T (.var 830) (.var 831) (.var 832) (.var 833) (.var 834) (.var 835) (.var 836) (.var 837) (.var 838) (.var 839) (.var 840)) (.var 852)))
    (.and (.eq (.var 852) (capOf railBound830))
    (.and (.le (.var 852) r)
    (.and (.lt i (.succ (.var 830)))
    (.and (gPRowAt (.var 831) (.var 832) (.var 833) (.var 834) i p_o)
          allRows830)))))

theorem ctxRowCap_boundIn (p i p_o r : Term) : AllBoundIn 800 906 (CtxRowCap p i p_o r) :=
  exList_boundIn ctxVars (by intro y hy; simp [ctxVars] at hy; omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (allBoundIn_lt _ _ _ _)
    (allBoundIn_and (allBoundIn_lt _ _ _ _)
    (allBoundIn_and (gPRowAt_boundIn _ _ _ _ _ _) allRows830_boundIn)))))

theorem ctxRowCap_subst {z : Nat} (hz : z < 830 ∨ 853 ≤ z) (p i p_o r s : Term) :
    (CtxRowCap p i p_o r).subst z s = CtxRowCap (p.subst z s) (i.subst z s) (p_o.subst z s) (r.subst z s) := by
  have hzNot : z ∉ ctxVars := by intro hm; simp [ctxVars] at hm; omega
  have hzOut : z < 830 ∨ 841 ≤ z := by omega
  have hz851 : z ≠ 851 := by omega
  rw [CtxRowCap, exList_subst_of_not_mem ctxVars _ hzNot]
  simp (disch := omega) only [form_subst_and, subst_le, Form.subst, Code.pairT_subst, tuple11T_subst,
    capOf_subst, railBound830_subst_outside hzOut, gPRowAt_subst hz851,
    allRows830_subst_outside hzOut, Term.subst, if_neg]
  rfl

theorem ctxRowCap_freeVars (p i p_o r : Term) (z : Nat) (hz : z ∈ (CtxRowCap p i p_o r).freeVars) :
    z ∈ p.vars ∨ z ∈ i.vars ∨ z ∈ p_o.vars ∨ z ∈ r.vars := by
  have h1 := exList_freeVars_sub ctxVars _ z hz
  rcases h1 with ⟨hb, hnot⟩
  have hnotC : ∀ w ∈ ctxVars, z ≠ w := fun w hw heq => hnot (heq ▸ hw)
  have hNot830 : ¬(830 ≤ z ∧ z < 841) := fun h => hnot (by simp [ctxVars]; omega)
  have hNot852 : z ≠ 852 := hnotC 852 (by simp [ctxVars])
  simp only [Form.freeVars, Form.and, Form.le, List.mem_append] at hb
  rcases hb with (hp | h11) | ((h852 | hrb) | ((h852' | hr) | ((hi | h830) | (hgp | hall))))
  · exact Or.inl hp
  · simp only [tuple11T, pairT_vars, Term.vars, List.mem_singleton] at h11
    exfalso
    rcases h11 with (rfl | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) | (rfl | rfl)) | rfl <;> omega
  · simp only [Term.vars, List.mem_singleton] at h852; exact absurd h852 hNot852
  · simp only [capOf, Term.vars, term_vars_num, List.mem_append, List.not_mem_nil, or_false, false_or] at hrb
    exact absurd (railBound830_vars z hrb) hNot830
  · simp only [Term.vars, List.mem_singleton] at h852'; exact absurd h852' hNot852
  · exact Or.inr (Or.inr (Or.inr hr))
  · exact Or.inr (Or.inl hi)
  · simp only [Term.vars, List.mem_singleton] at h830; exact absurd (by omega) hNot830
  · rcases gPRowAt_freeVars _ _ _ _ _ _ z hgp with h | h | h | h | h | h
    · simp [Term.vars] at h; exact absurd (by omega) hNot830
    · simp [Term.vars] at h; exact absurd (by omega) hNot830
    · simp [Term.vars] at h; exact absurd (by omega) hNot830
    · simp [Term.vars] at h; exact absurd (by omega) hNot830
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · exact absurd (allRows830_freeVars z hall) hNot830

/-- Introduce `CtxRowCap p i p_o r` from the concrete variables `0..10` and `cap` (`allRows`, `gPRow`). -/
theorem ctxRowCap_intro {Γ : List Form} {p i p_o r cap : Term}
    (hp : TermBelow 800 p) (hi : TermBelow 800 i) (hpo : TermBelow 800 p_o) (hr : TermBelow 800 r)
    (hcap : TermBelow 800 cap) (hi21 : 21 ∉ i.vars) (hpo21 : 21 ∉ p_o.vars)
    (hEqP : Prov Γ (.eq p (pairT (tuple11T (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)) cap)))
    (hEqCap : Prov Γ (.eq cap (capOf railBound)))
    (hCapR : Prov Γ (.le cap r))
    (hLtI : Prov Γ (.lt i (.succ (.var 0))))
    (hGP : Prov Γ (gPRow i p_o))
    (hAll : Prov Γ allRows) :
    Prov Γ (CtxRowCap p i p_o r) := by
  have hSubAll : substTerms ctxVars [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10, cap] allRows830 = allRowsHi := by
    have h1 : substTerms [830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840]
        [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10] allRows830 = allRowsHi :=
      allRows830_substVars
    have hNot852 : 852 ∉ allRowsHi.freeVars := fun hm => by
      rw [allRowsHi, renameFormAbove_freeVars] at hm
      rcases hm with ⟨v, hv, heq⟩; have := allRows_freeBelow v hv; unfold renameVarAbove at heq; split at heq <;> omega
    change (substTerms [830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840]
      [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10] allRows830).subst 852 cap = allRowsHi
    rw [h1, ND.form_subst_of_not_free allRowsHi 852 cap hNot852]
  have hSubRB : (substTerms [830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840]
      [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10]
      (.eq (.var 852) (capOf railBound830))).subst 852 cap = .eq cap (capOf railBound) := by
    have hRB : substShiftBackT 830 [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] railBound830 = railBound := railBound830_substVars
    have hRB2 : (((((((((((railBound830.subst 830 (.var 0)).subst 831 (.var 1)).subst 832 (.var 2)).subst 833 (.var 3)).subst 834 (.var 4)).subst 835 (.var 5)).subst 836 (.var 6)).subst 837 (.var 7)).subst 838 (.var 8)).subst 839 (.var 9)).subst 840 (.var 10)) = railBound := hRB
    simp only [substTerms, Form.subst, capOf_subst, Term.subst, hRB2, ↓reduceIte,
      show (852 : Nat) ≠ 830 by omega, show (852 : Nat) ≠ 831 by omega, show (852 : Nat) ≠ 832 by omega,
      show (852 : Nat) ≠ 833 by omega, show (852 : Nat) ≠ 834 by omega, show (852 : Nat) ≠ 835 by omega,
      show (852 : Nat) ≠ 836 by omega, show (852 : Nat) ≠ 837 by omega, show (852 : Nat) ≠ 838 by omega,
      show (852 : Nat) ≠ 839 by omega, show (852 : Nat) ≠ 840 by omega,
      term_subst_of_not_free railBound 852 cap (termBelow_not_mem (termBelow_mono (N := 800) (by omega) termBelow_railBound) (by omega))]
  refine exI_list_b ctxVars [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10, cap] _
    rfl (by decide) (by decide) (by simp [tbV8, hcap])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _)
      (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (gPRowAt_boundIn _ _ _ _ _ _) allRows830_boundIn))))) ?_
  have hBodyEq : substTerms ctxVars [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10, cap]
      (.and (.eq p (pairT (tuple11T (.var 830) (.var 831) (.var 832) (.var 833) (.var 834) (.var 835) (.var 836) (.var 837) (.var 838) (.var 839) (.var 840)) (.var 852)))
      (.and (.eq (.var 852) (capOf railBound830))
      (.and (.le (.var 852) r)
      (.and (.lt i (.succ (.var 830)))
      (.and (gPRowAt (.var 831) (.var 832) (.var 833) (.var 834) i p_o)
            allRows830))))) =
      (.and (.eq p (pairT (tuple11T (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)) cap))
      (.and (.eq cap (capOf railBound))
      (.and (.le cap r)
      (.and (.lt i (.succ (.var 0)))
      (.and (gPRowAt (.var 1) (.var 2) (.var 3) (.var 4) i p_o)
            allRowsHi))))) := by
    have hDistAnd : ∀ (ys : List Nat) (ts : List Term) (a b : Form),
        substTerms ys ts (.and a b) = .and (substTerms ys ts a) (substTerms ys ts b) := by
      intro ys; induction ys with
      | nil => intro ts a b; cases ts <;> rfl
      | cons y ys ih => intro ts a b; cases ts with | nil => rfl | cons t ts => exact ih ts (a.subst y t) (b.subst y t)
    rw [hDistAnd, hDistAnd, hDistAnd, hDistAnd, hDistAnd, hSubAll]
    have h2 : substTerms ctxVars [.var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8, .var 9, .var 10, cap]
        (.eq (.var 852) (capOf railBound830)) = .eq cap (capOf railBound) := hSubRB
    rw [h2]
    congr 1
    · simp (disch := omega) only [ctxVars, substTerms, Form.subst, Code.pairT_subst, tuple11T_subst, Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp]
    · congr 1; congr 1
      · simp (disch := omega) only [ctxVars, substTerms, Form.le, Form.subst, Term.subst, ↓reduceIte, if_neg, tb_sub_800 hr]
      · congr 1
        · simp (disch := omega) only [ctxVars, substTerms, Form.subst, Term.subst, ↓reduceIte, if_neg, tb_sub_800 hi]
        · congr 1
          simp (disch := omega) only [ctxVars, substTerms, gPRowAt_subst (z := 830) (by omega), gPRowAt_subst (z := 831) (by omega),
            gPRowAt_subst (z := 832) (by omega), gPRowAt_subst (z := 833) (by omega), gPRowAt_subst (z := 834) (by omega),
            gPRowAt_subst (z := 835) (by omega), gPRowAt_subst (z := 836) (by omega), gPRowAt_subst (z := 837) (by omega),
            gPRowAt_subst (z := 838) (by omega), gPRowAt_subst (z := 839) (by omega), gPRowAt_subst (z := 840) (by omega),
            gPRowAt_subst (z := 852) (by omega), Term.subst, ↓reduceIte, if_neg, tb_sub_800 hi, tb_sub_800 hpo]
  rw [hBodyEq]
  exact andI hEqP (andI hEqCap (andI hCapR (andI hLtI (andI (gPRow_to_gPRowAt hi hpo hi21 hpo21 hGP)
    (impE (andEL (ofDerives allRows_iff_allRowsHi)) hAll)))))

/-- Unpack `CtxRowCap p i p_o r` directly into concrete variables `0..10` and `29`, immediately
    delivering `allRows` and `gPRow i p_o` so all `ObjectConSyntax` theorems apply verbatim! -/
theorem ctxRowCap_unpack {Γ : List Form} {p i p_o r : Term} {q : Form}
    (hp : TermBelow 800 p) (hi : TermBelow 800 i) (hpo : TermBelow 800 p_o) (hr : TermBelow 800 r)
    (hi21 : 21 ∉ i.vars) (hpo21 : 21 ∉ p_o.vars)
    (hYFr : ∀ y ∈ ctxVars, FreshInCtx y Γ ∧ y ∉ q.freeVars)
    (hVFr : ∀ v ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 29] : List Nat),
      FreshInCtx v Γ ∧ v ∉ q.freeVars ∧ v ∉ p.vars ∧ v ∉ i.vars ∧ v ∉ p_o.vars ∧ v ∉ r.vars)
    (hbody : Prov
      ((.and (.eq p (pairT (tuple11T (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)) (.var 29)))
      (.and (.eq (.var 29) (capOf railBound))
      (.and (.le (.var 29) r)
      (.and (.lt i (.succ (.var 0)))
      (.and (gPRow i p_o) allRows))))) :: Γ) q) :
    Prov (CtxRowCap p i p_o r :: Γ) q := by
  refine exE_list_fresh_head ctxVars [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 29] rfl
    (by intro y hy; simp [ctxVars] at hy; omega) (by decide)
    (by decide) (by decide)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _)
      (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (gPRowAt_boundIn _ _ _ _ _ _) allRows830_boundIn)))))
    hYFr
    (fun v hv => by
      have hfv := hVFr v hv
      refine ⟨hfv.1, hfv.2.1, fun hm => ?_⟩
      rcases ctxRowCap_freeVars p i p_o r v hm with h | h | h | h
      · exact hfv.2.2.1 h
      · exact hfv.2.2.2.1 h
      · exact hfv.2.2.2.2.1 h
      · exact hfv.2.2.2.2.2 h) ?_
  have hBodyEq : substVars ctxVars [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 29]
      (.and (.eq p (pairT (tuple11T (.var 830) (.var 831) (.var 832) (.var 833) (.var 834) (.var 835) (.var 836) (.var 837) (.var 838) (.var 839) (.var 840)) (.var 852)))
      (.and (.eq (.var 852) (capOf railBound830))
      (.and (.le (.var 852) r)
      (.and (.lt i (.succ (.var 830)))
      (.and (gPRowAt (.var 831) (.var 832) (.var 833) (.var 834) i p_o)
            allRows830))))) =
      (.and (.eq p (pairT (tuple11T (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)) (.var 29)))
      (.and (.eq (.var 29) (capOf railBound))
      (.and (.le (.var 29) r)
      (.and (.lt i (.succ (.var 0)))
      (.and (gPRowAt (.var 1) (.var 2) (.var 3) (.var 4) i p_o)
            allRowsHi))))) := by
    have hDistAnd : ∀ (ys vs : List Nat) (a b : Form),
        substVars ys vs (.and a b) = .and (substVars ys vs a) (substVars ys vs b) := by
      intro ys; induction ys with
      | nil => intro vs a b; cases vs <;> rfl
      | cons y ys ih => intro vs a b; cases vs with | nil => rfl | cons v vs => exact ih vs (a.subst y (.var v)) (b.subst y (.var v))
    have hSubAll : substVars ctxVars [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 29] allRows830 = allRowsHi := by
      have hNot852 : 852 ∉ allRowsHi.freeVars := fun hm => by
        rw [allRowsHi, renameFormAbove_freeVars] at hm
        rcases hm with ⟨v, hv, heq⟩; have := allRows_freeBelow v hv; unfold renameVarAbove at heq; split at heq <;> omega
      change (substVars [830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] allRows830).subst 852 (.var 29) = allRowsHi
      rw [allRows830_substVars, ND.form_subst_of_not_free allRowsHi 852 (.var 29) hNot852]
    have hRB2 : (((((((((((railBound830.subst 830 (.var 0)).subst 831 (.var 1)).subst 832 (.var 2)).subst 833 (.var 3)).subst 834 (.var 4)).subst 835 (.var 5)).subst 836 (.var 6)).subst 837 (.var 7)).subst 838 (.var 8)).subst 839 (.var 9)).subst 840 (.var 10)) = railBound :=
      railBound830_substVars
    have hSubRB : substVars ctxVars [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 29] (.eq (.var 852) (capOf railBound830)) = .eq (.var 29) (capOf railBound) := by
      simp only [ctxVars, substVars, Form.subst, capOf_subst, Term.subst, hRB2, ↓reduceIte,
        show (852 : Nat) ≠ 830 by omega, show (852 : Nat) ≠ 831 by omega, show (852 : Nat) ≠ 832 by omega,
        show (852 : Nat) ≠ 833 by omega, show (852 : Nat) ≠ 834 by omega, show (852 : Nat) ≠ 835 by omega,
        show (852 : Nat) ≠ 836 by omega, show (852 : Nat) ≠ 837 by omega, show (852 : Nat) ≠ 838 by omega,
        show (852 : Nat) ≠ 839 by omega, show (852 : Nat) ≠ 840 by omega,
        term_subst_of_not_free railBound 852 (.var 29) (termBelow_not_mem (termBelow_mono (N := 800) (by omega) termBelow_railBound) (by omega))]
    rw [hDistAnd, hDistAnd, hDistAnd, hDistAnd, hDistAnd, hSubAll, hSubRB]
    congr 1
    · simp (disch := omega) only [ctxVars, substVars, Form.subst, Code.pairT_subst, tuple11T_subst, Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp]
    · congr 1; congr 1
      · simp (disch := omega) only [ctxVars, substVars, Form.le, Form.subst, Term.subst, ↓reduceIte, if_neg, tb_sub_800 hr]
      · congr 1
        · simp (disch := omega) only [ctxVars, substVars, Form.subst, Term.subst, ↓reduceIte, if_neg, tb_sub_800 hi]
        · congr 1
          simp (disch := omega) only [ctxVars, substVars, gPRowAt_subst (z := 830) (by omega), gPRowAt_subst (z := 831) (by omega),
            gPRowAt_subst (z := 832) (by omega), gPRowAt_subst (z := 833) (by omega), gPRowAt_subst (z := 834) (by omega),
            gPRowAt_subst (z := 835) (by omega), gPRowAt_subst (z := 836) (by omega), gPRowAt_subst (z := 837) (by omega),
            gPRowAt_subst (z := 838) (by omega), gPRowAt_subst (z := 839) (by omega), gPRowAt_subst (z := 840) (by omega),
            gPRowAt_subst (z := 852) (by omega), Term.subst, ↓reduceIte, if_neg, tb_sub_800 hi, tb_sub_800 hpo]
  rw [hBodyEq]
  have hConv : Prov
      ((.and (.eq p (pairT (tuple11T (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)) (.var 29)))
      (.and (.eq (.var 29) (capOf railBound))
      (.and (.le (.var 29) r)
      (.and (.lt i (.succ (.var 0)))
      (.and (gPRowAt (.var 1) (.var 2) (.var 3) (.var 4) i p_o)
            allRowsHi))))) :: Γ)
      (.and (.eq p (pairT (tuple11T (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)) (.var 29)))
      (.and (.eq (.var 29) (capOf railBound))
      (.and (.le (.var 29) r)
      (.and (.lt i (.succ (.var 0)))
      (.and (gPRow i p_o) allRows))))) :=
    andI (andEL assumeHead)
      (andI (andEL (andER assumeHead))
      (andI (andEL (andER (andER assumeHead)))
      (andI (andEL (andER (andER (andER assumeHead))))
      (andI (gPRowAt_to_gPRow hi hpo hi21 hpo21 (andEL (andER (andER (andER (andER assumeHead))))))
            (impE (andER (ofDerives allRows_iff_allRowsHi)) (andER (andER (andER (andER (andER assumeHead))))))))))
  exact cut hConv (weakSub (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hm
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hbody)

/-! ## 3. Oracle Tag Constructors, 7 Clause Predicates, and `paOracle : BuchholzOracle` -/

abbrev ov0 : Nat := 860
abbrev ov1 : Nat := 861
abbrev ov2 : Nat := 862
abbrev ov3 : Nat := 863
abbrev ov4 : Nat := 864
abbrev ov5 : Nat := 865
abbrev ov6 : Nat := 866
abbrev ov7 : Nat := 867
abbrev ov8 : Nat := 868

def tagAllId (f : Term) : Term := tagT 0 f
def tagAllGen (j env p_o : Term) : Term := tagT 1 (pair3T j env p_o)
def tagAllDist (a' na' nb' : Term) : Term := tagT 2 (pair3T a' na' nb')
def tagAllVac (env p_o : Term) : Term := tagT 3 (pairT env p_o)
def tagAllInd (env p_o r_o : Term) : Term := tagT 4 (pair3T env p_o r_o)
def tagLazyId (f : Term) : Term := tagT 0 f
def tagLazyRow (i env p_o : Term) : Term := tagT 1 (pair3T i env p_o)

theorem termBelow_tagAllId {N : Nat} {f : Term} (hf : TermBelow N f) : TermBelow N (tagAllId f) :=
  termBelow_tagT 0 hf
theorem termBelow_tagAllGen {N : Nat} {j env p_o : Term} (hj : TermBelow N j) (he : TermBelow N env) (hp : TermBelow N p_o) :
    TermBelow N (tagAllGen j env p_o) := termBelow_tagT 1 (termBelow_pair3T hj he hp)
theorem termBelow_tagAllDist {N : Nat} {a' na' nb' : Term} (h1 : TermBelow N a') (h2 : TermBelow N na') (h3 : TermBelow N nb') :
    TermBelow N (tagAllDist a' na' nb') := termBelow_tagT 2 (termBelow_pair3T h1 h2 h3)
theorem termBelow_tagAllVac {N : Nat} {env p_o : Term} (he : TermBelow N env) (hp : TermBelow N p_o) :
    TermBelow N (tagAllVac env p_o) := termBelow_tagT 3 (termBelow_pairT he hp)
theorem termBelow_tagAllInd {N : Nat} {env p_o r_o : Term} (he : TermBelow N env) (hp : TermBelow N p_o) (hr : TermBelow N r_o) :
    TermBelow N (tagAllInd env p_o r_o) := termBelow_tagT 4 (termBelow_pair3T he hp hr)
theorem termBelow_tagLazyId {N : Nat} {f : Term} (hf : TermBelow N f) : TermBelow N (tagLazyId f) :=
  termBelow_tagT 0 hf
theorem termBelow_tagLazyRow {N : Nat} {i env p_o : Term} (hi : TermBelow N i) (he : TermBelow N env) (hp : TermBelow N p_o) :
    TermBelow N (tagLazyRow i env p_o) := termBelow_tagT 1 (termBelow_pair3T hi he hp)

/-- 2*i + 2: ordinal multiplier for Hilbert row `i` (gives full `+ω` headroom for MP & Gen). -/
def rowOrdCount (i : Term) : Term := .add (.add i i) (.num 2)

theorem termBelow_rowOrdCount {N : Nat} {i : Term} (hi : TermBelow N i) : TermBelow N (rowOrdCount i) :=
  termBelow_add (termBelow_add hi hi) (termBelow_num N 2)

theorem rowOrdCount_subst (i : Term) (z : Nat) (s : Term) :
    (rowOrdCount i).subst z s = rowOrdCount (i.subst z s) := by
  simp [rowOrdCount, Term.subst]

def paAllId (_p tag x a Γ α _r _s : Term) : Form :=
  exList [ov0, ov1]
    (.and (.eq tag (tagAllId (allF x a)))
    (.and (NegF a (.var ov0))
    (.and (MemL (exF x (.var ov0)) Γ)
    (.and (RankF (allF x a) (.var ov1))
          (RepeatOmegaO zeroO (.add (.mul (.num 4) (.var ov1)) (.num 1)) α)))))

def paAllGen (p tag x a _Γ α r s : Term) : Form :=
  exList [ov0, ov1, ov2, ov3]
    (.and (.eq tag (tagAllGen (.var ov0) (.var ov1) (.var ov2)))
    (.and (CtxRowCap p (.var ov0) (.var ov2) r)
    (.and (EnvOk nilL (.var ov1))
    (.and (EnvBound (.var ov1) s)
    (.and (CloseF .zero (consL (bindVar x) (.var ov1)) (.var ov2) a)
    (.and (RepeatOmegaO oneO (rowOrdCount (.var ov0)) (.var ov3))
          (AddO (.var ov3) oneO α)))))))

def paAllDist (_p tag x a Γ α _r _s : Term) : Form :=
  exList [ov0, ov1, ov2, ov3, ov4, ov5]
    (.and (.eq tag (tagAllDist (.var ov0) (.var ov1) (.var ov2)))
    (.and (MemL (exF x (andF (.var ov0) (.var ov2))) Γ)
    (.and (MemL (exF x (.var ov1)) Γ)
    (.and (FormOk (consL x nilL) (.var ov0))
    (.and (FormOk (consL x nilL) (.var ov1))
    (.and (FormOk (consL x nilL) (.var ov2))
    (.and (NegF (.var ov0) (.var ov1))
    (.and (NegF a (.var ov2))
    (.and (RankF (.var ov0) (.var ov3))
    (.and (RankF a (.var ov4))
    (.and (.le (.var ov3) (.var ov5))
    (.and (.le (.var ov4) (.var ov5))
          (RepeatOmegaO zeroO (.add (.mul (.num 4) (.var ov5)) (.num 8)) α)))))))))))))

def paAllVac (_p tag x a Γ α _r _s : Term) : Form :=
  exList [ov0, ov1, ov2, ov3]
    (.and (.eq tag (tagAllVac (.var ov0) (.var ov1)))
    (.and (EnvOk nilL (.var ov0))
    (.and (NotFreeFO x (.var ov1))
    (.and (CloseF .zero (.var ov0) (.var ov1) a)
    (.and (CloseF (.num 1) (.var ov0) (.var ov1) (.var ov2))
    (.and (MemL (.var ov2) Γ)
    (.and (RankF a (.var ov3))
          (RepeatOmegaO zeroO (.add (.mul (.num 4) (.var ov3)) (.num 3)) α))))))))

def paAllInd (p tag x a Γ α _r _s : Term) : Form :=
  exList [ov0, ov1, ov2, ov3, ov4, ov5, ov6, ov7, ov8]
    (.and (.eq tag (tagAllInd (.var ov0) (.var ov1) (.var ov2)))
    (.and (.eq p (pairT (.var ov7) (.var ov8)))
    (.and (EnvOk nilL (.var ov0))
    (.and (CloseF .zero (consL (bindVar x) (.var ov0)) (.var ov1) a)
    (.and (CloseF (.num 1) (consL (bindVar x) (.var ov0)) (.var ov1) (.var ov3))
    (.and (CloseF (.num 1) (consL (bindVar x) (.var ov0)) (.var ov2) (.var ov4))
    (.and (SafeSubstO x (tsO (tvO x)) (.var ov1))
    (.and (SubstFO x (tsO (tvO x)) (.var ov1) (.var ov2))
    (.and (InstF x .zero (.var ov3) (.var ov5))
    (.and (MemL (.var ov5) Γ)
    (.and (MemL (exF x (andF a (.var ov4))) Γ)
    (.and (RankF a (.var ov6))
    (.and (.le (.add (.mul (.num 4) (.var ov6)) (.num 4)) (.var ov8))
          (.eq α omegaO))))))))))))))

def paAllLeaf (p tag x a Γ α r s : Term) : Form :=
  .or (paAllId p tag x a Γ α r s)
  (.or (paAllGen p tag x a Γ α r s)
  (.or (paAllDist p tag x a Γ α r s)
  (.or (paAllVac p tag x a Γ α r s)
       (paAllInd p tag x a Γ α r s))))

def paLazyId (_p tag Γ α _r _s : Term) : Form :=
  exList [ov0, ov1, ov2]
    (.and (.eq tag (tagLazyId (.var ov0)))
    (.and (FormOk nilL (.var ov0))
    (.and (NegF (.var ov0) (.var ov1))
    (.and (MemL (.var ov0) Γ)
    (.and (MemL (.var ov1) Γ)
    (.and (RankF (.var ov0) (.var ov2))
          (RepeatOmegaO zeroO (.add (.mul (.num 4) (.var ov2)) (.num 2)) α)))))))

def paLazyRow (p tag Γ α r s : Term) : Form :=
  exList [ov0, ov1, ov2, ov3]
    (.and (.eq tag (tagLazyRow (.var ov0) (.var ov1) (.var ov2)))
    (.and (CtxRowCap p (.var ov0) (.var ov2) r)
    (.and (EnvOk nilL (.var ov1))
    (.and (EnvBound (.var ov1) s)
    (.and (CloseF .zero (.var ov1) (.var ov2) (.var ov3))
    (.and (MemL (.var ov3) Γ)
          (RepeatOmegaO oneO (rowOrdCount (.var ov0)) α)))))))

def paLazyLeaf (p tag Γ α r s : Term) : Form :=
  .or (paLazyId p tag Γ α r s) (paLazyRow p tag Γ α r s)

/-! ### `boundIn`, `subst`, `freeVars` for `paAllLeaf` and `paLazyLeaf` -/

theorem paAllId_boundIn (p tag x a Γ α r s : Term) : AllBoundIn 800 906 (paAllId p tag x a Γ α r s) :=
  exList_boundIn _ (by decide)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _)
      (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _)))))

theorem paAllGen_boundIn (p tag x a Γ α r s : Term) : AllBoundIn 800 906 (paAllGen p tag x a Γ α r s) :=
  exList_boundIn _ (by decide)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (ctxRowCap_boundIn _ _ _ _)
      (allBoundIn_and (envOk_boundIn _ _) (allBoundIn_and (envBound_boundIn _ _)
        (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (addO_boundIn _ _ _)))))))

theorem paAllDist_boundIn (p tag x a Γ α r s : Term) : AllBoundIn 800 906 (paAllDist p tag x a Γ α r s) :=
  exList_boundIn _ (by decide)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _)
      (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _)
        (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _)
          (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _)
            (allBoundIn_and (allBoundIn_lt _ _ _ _) (repeatOmegaO_boundIn _ _ _)))))))))))))

theorem paAllVac_boundIn (p tag x a Γ α r s : Term) : AllBoundIn 800 906 (paAllVac p tag x a Γ α r s) :=
  exList_boundIn _ (by decide)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (envOk_boundIn _ _) (allBoundIn_and (notFreeFO_boundIn _ _)
      (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _)
        (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _))))))))

theorem paAllInd_boundIn (p tag x a Γ α r s : Term) : AllBoundIn 800 906 (paAllInd p tag x a Γ α r s) :=
  exList_boundIn _ (by decide)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
      (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _)
        (allBoundIn_and (safeSubstO_boundIn _ _ _) (allBoundIn_and (substFO_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _)
          (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _)
            (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_eq _ _ _ _))))))))))))))

theorem paAllLeaf_boundIn (p tag x a Γ α r s : Term) : AllBoundIn 800 906 (paAllLeaf p tag x a Γ α r s) :=
  allBoundIn_or (paAllId_boundIn p tag x a Γ α r s) (allBoundIn_or (paAllGen_boundIn p tag x a Γ α r s)
    (allBoundIn_or (paAllDist_boundIn p tag x a Γ α r s) (allBoundIn_or (paAllVac_boundIn p tag x a Γ α r s) (paAllInd_boundIn p tag x a Γ α r s))))

theorem paLazyId_boundIn (p tag Γ α r s : Term) : AllBoundIn 800 906 (paLazyId p tag Γ α r s) :=
  exList_boundIn _ (by decide)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (negF_boundIn _ _)
      (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _)
        (repeatOmegaO_boundIn _ _ _)))))))

theorem paLazyRow_boundIn (p tag Γ α r s : Term) : AllBoundIn 800 906 (paLazyRow p tag Γ α r s) :=
  exList_boundIn _ (by decide)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (ctxRowCap_boundIn _ _ _ _)
      (allBoundIn_and (envOk_boundIn _ _) (allBoundIn_and (envBound_boundIn _ _)
        (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (repeatOmegaO_boundIn _ _ _)))))))

theorem paLazyLeaf_boundIn (p tag Γ α r s : Term) : AllBoundIn 800 906 (paLazyLeaf p tag Γ α r s) :=
  allBoundIn_or (paLazyId_boundIn p tag Γ α r s) (paLazyRow_boundIn p tag Γ α r s)

theorem paAllLeaf_subst {z : Nat} (hz : z < 820 ∨ z = hornV ∨ 906 ≤ z) (p tag x a Γ α r s u : Term) :
    (paAllLeaf p tag x a Γ α r s).subst z u =
      paAllLeaf (p.subst z u) (tag.subst z u) (x.subst z u) (a.subst z u) (Γ.subst z u) (α.subst z u) (r.subst z u) (s.subst z u) := by
  have hzH : z < 900 ∨ 906 ≤ z := by rcases hz with h | rfl | h; exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inr h
  have hzC : z < 830 ∨ 853 ≤ z := by rcases hz with h | rfl | h; exact Or.inl (by omega); exact Or.inr (by omega); exact Or.inr (by omega)
  have hzFb0 : z ≠ fb0 := by rcases hz with h | rfl | h <;> omega
  have hNotOv : ∀ (ls : List Nat), (∀ w ∈ ls, 860 ≤ w ∧ w < 870) → z ∉ ls := fun ls hls hm => by
    have := hls z hm; rcases hz with h | rfl | h <;> omega
  have hne : ∀ w, 860 ≤ w → w < 870 → ¬ (w = z) := fun w h1 h2 => by rcases hz with h | rfl | h <;> omega
  simp (disch := first | omega | (apply hne; decide; decide)) only [
    paAllLeaf, paAllId, paAllGen, paAllDist, paAllVac, paAllInd,
    tagAllId, tagAllGen, tagAllDist, tagAllVac, tagAllInd,
    form_subst_or,
    exList_subst_of_not_mem [ov0, ov1] _ (hNotOv _ (by decide)),
    exList_subst_of_not_mem [ov0, ov1, ov2, ov3] _ (hNotOv _ (by decide)),
    exList_subst_of_not_mem [ov0, ov1, ov2, ov3, ov4, ov5] _ (hNotOv _ (by decide)),
    exList_subst_of_not_mem [ov0, ov1, ov2, ov3, ov4, ov5, ov6, ov7, ov8] _ (hNotOv _ (by decide)),
    form_subst_and, subst_le, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    rowOrdCount_subst, ND.term_subst_num,
    negF_subst hzH, memL_subst hzH, rankF_subst hzH, repeatOmegaO_subst hzH, ctxRowCap_subst hzC,
    envOk_subst hzFb0 hzH, envBound_subst hzH, closeF_subst hzH, addO_subst hzH, formOk_subst hzH,
    notFreeFO_subst hzH, safeSubstO_subst hzH, substFO_subst hzH, instF_subst hzH,
    Term.subst, if_neg]

theorem paLazyLeaf_subst {z : Nat} (hz : z < 820 ∨ z = hornV ∨ 906 ≤ z) (p tag Γ α r s u : Term) :
    (paLazyLeaf p tag Γ α r s).subst z u =
      paLazyLeaf (p.subst z u) (tag.subst z u) (Γ.subst z u) (α.subst z u) (r.subst z u) (s.subst z u) := by
  have hzH : z < 900 ∨ 906 ≤ z := by rcases hz with h | rfl | h; exact Or.inl (by omega); exact Or.inl (by omega); exact Or.inr h
  have hzC : z < 830 ∨ 853 ≤ z := by rcases hz with h | rfl | h; exact Or.inl (by omega); exact Or.inr (by omega); exact Or.inr (by omega)
  have hzFb0 : z ≠ fb0 := by rcases hz with h | rfl | h <;> omega
  have hNotOv : ∀ (ls : List Nat), (∀ w ∈ ls, 860 ≤ w ∧ w < 870) → z ∉ ls := fun ls hls hm => by
    have := hls z hm; rcases hz with h | rfl | h <;> omega
  have hne : ∀ w, 860 ≤ w → w < 870 → ¬ (w = z) := fun w h1 h2 => by rcases hz with h | rfl | h <;> omega
  simp (disch := first | omega | (apply hne; decide; decide)) only [
    paLazyLeaf, paLazyId, paLazyRow, tagLazyId, tagLazyRow,
    form_subst_or,
    exList_subst_of_not_mem [ov0, ov1, ov2] _ (hNotOv _ (by decide)),
    exList_subst_of_not_mem [ov0, ov1, ov2, ov3] _ (hNotOv _ (by decide)),
    form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consO_subst, rowOrdCount_subst, ND.term_subst_num,
    formOk_subst hzH, negF_subst hzH, memL_subst hzH, rankF_subst hzH, repeatOmegaO_subst hzH,
    ctxRowCap_subst hzC, envOk_subst hzFb0 hzH, envBound_subst hzH, closeF_subst hzH,
    Term.subst, if_neg]

theorem paAllLeaf_freeVars (p tag x a Γ α r s : Term) (z : Nat) (hz : z ∈ (paAllLeaf p tag x a Γ α r s).freeVars) :
    z ∈ p.vars ∨ z ∈ tag.vars ∨ z ∈ x.vars ∨ z ∈ a.vars ∨ z ∈ Γ.vars ∨ z ∈ α.vars ∨ z ∈ r.vars ∨ z ∈ s.vars := by
  rcases (mem_freeVars_or _ _).mp hz with hId | hRest
  · rcases exList_freeVars_sub _ _ z hId with ⟨hb, hnot⟩
    have hne : z ≠ ov0 ∧ z ≠ ov1 := ⟨fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp)⟩
    simp only [Form.freeVars, Form.and, List.mem_append] at hb
    rcases hb with (ht | htag) | (hneg | (hmem | (hrk | hrep)))
    · exact Or.inr (Or.inl ht)
    · simp only [tagAllId, tagT_vars, pairT_vars] at htag
      rcases htag with hx | ha; exact Or.inr (Or.inr (Or.inl hx)); exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars negFBody_valid _ z hneg)
      rcases this with ha | hv; exact Or.inr (Or.inr (Or.inr (Or.inl ha))); simp [Term.vars] at hv; exact absurd hv hne.1
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars memLBody_valid _ z hmem)
      rcases this with h1 | hG
      · simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h1
        rcases h1 with hx | hv; exact Or.inr (Or.inr (Or.inl hx)); exact absurd hv hne.1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG))))
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars rankFBody_valid _ z hrk)
      rcases this with h1 | hv
      · simp only [tagT_vars, pairT_vars] at h1
        rcases h1 with hx | ha; exact Or.inr (Or.inr (Or.inl hx)); exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
      · simp [Term.vars] at hv; exact absurd hv hne.2
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z hrep)
      rcases this with h0 | h1 | hα
      · simp [Term.vars] at h0
      · simp [Term.vars, term_vars_num] at h1; exact absurd h1 hne.2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hα)))))
  · rcases (mem_freeVars_or _ _).mp hRest with hGen | hRest2
    · rcases exList_freeVars_sub _ _ z hGen with ⟨hb, hnot⟩
      have hne : z ≠ ov0 ∧ z ≠ ov1 ∧ z ≠ ov2 ∧ z ≠ ov3 :=
        ⟨fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp)⟩
      simp only [Form.freeVars, Form.and, List.mem_append] at hb
      rcases hb with (ht | htag) | (hctx | (heo | (heb | (hcl | (hrep | hadd)))))
      · exact Or.inr (Or.inl ht)
      · simp only [tagAllGen, tagT_vars, pair3T_vars, Term.vars, List.mem_singleton] at htag
        rcases htag with rfl | rfl | rfl <;> simp at hne
      · rcases ctxRowCap_freeVars _ _ _ _ z hctx with hp | h0 | h2 | hr
        · exact Or.inl hp
        · simp [Term.vars] at h0; exact absurd h0 hne.1
        · simp [Term.vars] at h2; exact absurd h2 hne.2.2.1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))))
      · rcases envOk_freeVars _ _ z heo with h0 | h1
        · simp [Term.vars] at h0
        · simp [Term.vars] at h1; exact absurd h1 hne.2.1
      · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars envBoundBody_valid _ z heb)
        rcases this with h1 | hs
        · simp [Term.vars] at h1; exact absurd h1 hne.2.1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs))))))
      · have := hornDerivable_freeVars closeFBody_valid _ z hcl
        simp only [pairT_vars, consT, tagT_vars, Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at this
        rcases this with ((hx | h1) | h2) | ha
        · exact Or.inr (Or.inr (Or.inl hx))
        · exact absurd h1 hne.2.1
        · exact absurd h2 hne.2.2.1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
      · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z hrep)
        rcases this with h1 | h0 | h3
        · simp [consO_vars, Term.vars] at h1
        · simp [rowOrdCount, Term.vars, term_vars_num] at h0; exact absurd h0 hne.1
        · simp [Term.vars] at h3; exact absurd h3 hne.2.2.2
      · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars addBody_valid _ z hadd)
        rcases this with h3 | h1 | hα
        · simp [Term.vars] at h3; exact absurd h3 hne.2.2.2
        · simp [consO_vars, Term.vars] at h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hα)))))
    · rcases (mem_freeVars_or _ _).mp hRest2 with hDist | hRest3
      · rcases exList_freeVars_sub _ _ z hDist with ⟨hb, hnot⟩
        have hne : z ≠ ov0 ∧ z ≠ ov1 ∧ z ≠ ov2 ∧ z ≠ ov3 ∧ z ≠ ov4 ∧ z ≠ ov5 :=
          ⟨fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp),
           fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp)⟩
        simp only [Form.freeVars, Form.and, Form.le, List.mem_append] at hb
        rcases hb with (ht | htag) | (hm1 | (hm2 | (ho0 | (ho1 | (ho2 | (hn1 | (hn2 | (hr1 | (hr2 | ((hl1 | hl2) | ((hl3 | hl4) | hrep)))))))))))
        · exact Or.inr (Or.inl ht)
        · simp only [tagAllDist, tagT_vars, pair3T_vars, Term.vars, List.mem_singleton] at htag
          rcases htag with rfl | rfl | rfl <;> simp at hne
        · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars memLBody_valid _ z hm1)
          rcases this with h1 | hG
          · simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h1
            rcases h1 with hx | (rfl | rfl); exact Or.inr (Or.inr (Or.inl hx)); exact absurd rfl hne.1; exact absurd rfl hne.2.2.1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG))))
        · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars memLBody_valid _ z hm2)
          rcases this with h1 | hG
          · simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h1
            rcases h1 with hx | rfl; exact Or.inr (Or.inr (Or.inl hx)); exact absurd rfl hne.2.1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG))))
        · have := hornDerivable_freeVars formOkBody_valid _ z ho0
          simp only [consT, pairT_vars, Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this
          rcases this with hx | rfl; exact Or.inr (Or.inr (Or.inl hx)); exact absurd rfl hne.1
        · have := hornDerivable_freeVars formOkBody_valid _ z ho1
          simp only [consT, pairT_vars, Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this
          rcases this with hx | rfl; exact Or.inr (Or.inr (Or.inl hx)); exact absurd rfl hne.2.1
        · have := hornDerivable_freeVars formOkBody_valid _ z ho2
          simp only [consT, pairT_vars, Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this
          rcases this with hx | rfl; exact Or.inr (Or.inr (Or.inl hx)); exact absurd rfl hne.2.2.1
        · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars negFBody_valid _ z hn1)
          simp only [Term.vars, List.mem_singleton] at this; rcases this with rfl | rfl <;> simp at hne
        · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars negFBody_valid _ z hn2)
          rcases this with ha | h2; exact Or.inr (Or.inr (Or.inr (Or.inl ha))); simp [Term.vars] at h2; exact absurd h2 hne.2.2.1
        · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars rankFBody_valid _ z hr1)
          simp only [Term.vars, List.mem_singleton] at this; rcases this with rfl | rfl <;> simp at hne
        · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars rankFBody_valid _ z hr2)
          rcases this with ha | h4; exact Or.inr (Or.inr (Or.inr (Or.inl ha))); simp [Term.vars] at h4; exact absurd h4 hne.2.2.2.2.1
        · simp [Term.vars] at hl1; exact absurd hl1 hne.2.2.2.1
        · simp [Term.vars] at hl2; exact absurd hl2 hne.2.2.2.2.2
        · simp [Term.vars] at hl3; exact absurd hl3 hne.2.2.2.2.1
        · simp [Term.vars] at hl4; exact absurd hl4 hne.2.2.2.2.2
        · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z hrep)
          rcases this with h0 | h5 | hα
          · simp [Term.vars] at h0
          · simp [Term.vars, term_vars_num] at h5; exact absurd h5 hne.2.2.2.2.2
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hα)))))
      · rcases (mem_freeVars_or _ _).mp hRest3 with hVac | hInd
        · rcases exList_freeVars_sub _ _ z hVac with ⟨hb, hnot⟩
          have hne : z ≠ ov0 ∧ z ≠ ov1 ∧ z ≠ ov2 ∧ z ≠ ov3 :=
            ⟨fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp)⟩
          simp only [Form.freeVars, Form.and, List.mem_append] at hb
          rcases hb with (ht | htag) | (heo | (hnf | (hc0 | (hc1 | (hm | (hrk | hrep))))))
          · exact Or.inr (Or.inl ht)
          · simp only [tagAllVac, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at htag
            rcases htag with rfl | rfl <;> simp at hne
          · rcases envOk_freeVars _ _ z heo with h0 | h1
            · simp [Term.vars] at h0
            · simp [Term.vars] at h1; exact absurd h1 hne.1
          · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars notFreeFOBody_valid _ z hnf)
            rcases this with hx | h1; exact Or.inr (Or.inr (Or.inl hx)); simp [Term.vars] at h1; exact absurd h1 hne.2.1
          · have := hornDerivable_freeVars closeFBody_valid _ z hc0
            simp only [pairT_vars, Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at this
            rcases this with (rfl | rfl) | ha; exact absurd rfl hne.1; exact absurd rfl hne.2.1; exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
          · have := hornDerivable_freeVars closeFBody_valid _ z hc1
            simp only [pairT_vars, Term.vars, term_vars_num, List.mem_singleton, List.not_mem_nil, false_or] at this
            rcases this with (rfl | rfl) | rfl <;> simp at hne
          · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars memLBody_valid _ z hm)
            rcases this with h2 | hG; simp [Term.vars] at h2; exact absurd h2 hne.2.2.1; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG))))
          · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars rankFBody_valid _ z hrk)
            rcases this with ha | h3; exact Or.inr (Or.inr (Or.inr (Or.inl ha))); simp [Term.vars] at h3; exact absurd h3 hne.2.2.2
          · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z hrep)
            rcases this with h0 | h3 | hα
            · simp [Term.vars] at h0
            · simp [Term.vars, term_vars_num] at h3; exact absurd h3 hne.2.2.2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hα)))))
        · rcases exList_freeVars_sub _ _ z hInd with ⟨hb, hnot⟩
          have hne : ∀ w, 860 ≤ w → w ≤ 868 → z ≠ w := fun w h1 h2 heq =>
            hnot (by subst heq; simp only [ov0, ov1, ov2, ov3, ov4, ov5, ov6, ov7, ov8, List.mem_cons, List.not_mem_nil, or_false]; omega)
          simp only [Form.freeVars, Form.and, Form.le, List.mem_append] at hb
          rcases hb with (ht | htag) | ((hp | hp2) | (heo | (hc0 | (hc1 | (hc2 | (hss | (hsf | (hi | (hm1 | (hm2 | (hrk | ((hl1 | hl2) | (hα | hω)))))))))))))
          · exact Or.inr (Or.inl ht)
          · simp only [tagAllInd, tagT_vars, pair3T_vars, Term.vars, List.mem_singleton] at htag
            rcases htag with rfl | rfl | rfl <;> exact absurd rfl (hne _ (by dsimp only [ov0, ov1, ov2]; omega) (by dsimp only [ov0, ov1, ov2]; omega))
          · exact Or.inl hp
          · simp only [pairT_vars, Term.vars, List.mem_singleton] at hp2
            rcases hp2 with rfl | rfl <;> exact absurd rfl (hne _ (by dsimp only [ov7, ov8]; omega) (by dsimp only [ov7, ov8]; omega))
          · rcases envOk_freeVars _ _ z heo with h0 | h1
            · simp [Term.vars] at h0
            · simp [Term.vars] at h1; exact absurd h1 (hne 860 (by omega) (by omega))
          · have := hornDerivable_freeVars closeFBody_valid _ z hc0
            simp only [consT, pairT_vars, tagT_vars, Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at this
            rcases this with ((hx | h0) | h1) | ha
            · exact Or.inr (Or.inr (Or.inl hx))
            · exact absurd h0 (hne 860 (by omega) (by omega))
            · exact absurd h1 (hne 861 (by omega) (by omega))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
          · have := hornDerivable_freeVars closeFBody_valid _ z hc1
            simp only [consT, pairT_vars, tagT_vars, Term.vars, term_vars_num, List.mem_singleton, List.not_mem_nil, false_or] at this
            rcases this with ((hx | h0) | h1) | h3
            · exact Or.inr (Or.inr (Or.inl hx))
            · exact absurd h0 (hne 860 (by omega) (by omega))
            · exact absurd h1 (hne 861 (by omega) (by omega))
            · exact absurd h3 (hne 863 (by omega) (by omega))
          · have := hornDerivable_freeVars closeFBody_valid _ z hc2
            simp only [consT, pairT_vars, tagT_vars, Term.vars, term_vars_num, List.mem_singleton, List.not_mem_nil, false_or] at this
            rcases this with ((hx | h0) | h2) | h4
            · exact Or.inr (Or.inr (Or.inl hx))
            · exact absurd h0 (hne 860 (by omega) (by omega))
            · exact absurd h2 (hne 862 (by omega) (by omega))
            · exact absurd h4 (hne 864 (by omega) (by omega))
          · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars safeSubstOBody_valid _ z hss)
            simp only [tagT_vars, Term.vars, List.mem_singleton] at this
            rcases this with hx | hx | h1
            · exact Or.inr (Or.inr (Or.inl hx))
            · exact Or.inr (Or.inr (Or.inl hx))
            · exact absurd h1 (hne 861 (by omega) (by omega))
          · have := hornDerivable_freeVars substFOBody_valid _ z hsf
            simp only [pairT_vars, tagT_vars, Term.vars, List.mem_singleton] at this
            rcases this with ((hx | hx) | h1) | h2
            · exact Or.inr (Or.inr (Or.inl hx))
            · exact Or.inr (Or.inr (Or.inl hx))
            · exact absurd h1 (hne 861 (by omega) (by omega))
            · exact absurd h2 (hne 862 (by omega) (by omega))
          · have := hornDerivable_freeVars instFBody_valid _ z hi
            simp only [pairT_vars, Term.vars, List.mem_singleton, List.not_mem_nil, or_false] at this
            rcases this with (hx | h3) | h5
            · exact Or.inr (Or.inr (Or.inl hx))
            · exact absurd h3 (hne 863 (by omega) (by omega))
            · exact absurd h5 (hne 865 (by omega) (by omega))
          · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars memLBody_valid _ z hm1)
            rcases this with h5 | hG
            · simp [Term.vars] at h5; exact absurd h5 (hne 865 (by omega) (by omega))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG))))
          · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars memLBody_valid _ z hm2)
            rcases this with h1 | hG
            · simp only [tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at h1
              rcases h1 with hx | (ha | h4)
              · exact Or.inr (Or.inr (Or.inl hx))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
              · exact absurd h4 (hne 864 (by omega) (by omega))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hG))))
          · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars rankFBody_valid _ z hrk)
            rcases this with ha | h6
            · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
            · simp [Term.vars] at h6; exact absurd h6 (hne 866 (by omega) (by omega))
          · simp [Term.vars, term_vars_num] at hl1; exact absurd hl1 (hne 866 (by omega) (by omega))
          · simp [Term.vars] at hl2; exact absurd hl2 (hne 868 (by omega) (by omega))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hα)))))
          · simp [consO_vars, Term.vars] at hω

theorem paLazyLeaf_freeVars (p tag Γ α r s : Term) (z : Nat) (hz : z ∈ (paLazyLeaf p tag Γ α r s).freeVars) :
    z ∈ p.vars ∨ z ∈ tag.vars ∨ z ∈ Γ.vars ∨ z ∈ α.vars ∨ z ∈ r.vars ∨ z ∈ s.vars := by
  rcases (mem_freeVars_or _ _).mp hz with hId | hRow
  · rcases exList_freeVars_sub _ _ z hId with ⟨hb, hnot⟩
    have hne : z ≠ ov0 ∧ z ≠ ov1 ∧ z ≠ ov2 :=
      ⟨fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp)⟩
    simp only [Form.freeVars, Form.and, List.mem_append] at hb
    rcases hb with (ht | htag) | (hok | (hneg | (hm1 | (hm2 | (hrk | hrep)))))
    · exact Or.inr (Or.inl ht)
    · simp [tagLazyId, tagT_vars, Term.vars] at htag; exact absurd htag hne.1
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars formOkBody_valid _ z hok)
      simp only [Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at this; exact absurd this hne.1
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars negFBody_valid _ z hneg)
      simp only [Term.vars, List.mem_singleton] at this; rcases this with rfl | rfl <;> simp at hne
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars memLBody_valid _ z hm1)
      rcases this with h0 | hG; simp [Term.vars] at h0; exact absurd h0 hne.1; exact Or.inr (Or.inr (Or.inl hG))
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars memLBody_valid _ z hm2)
      rcases this with h1 | hG; simp [Term.vars] at h1; exact absurd h1 hne.2.1; exact Or.inr (Or.inr (Or.inl hG))
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars rankFBody_valid _ z hrk)
      simp only [Term.vars, List.mem_singleton] at this; rcases this with rfl | rfl <;> simp at hne
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z hrep)
      rcases this with h0 | h2 | hα
      · simp [Term.vars] at h0
      · simp [Term.vars, term_vars_num] at h2; exact absurd h2 hne.2.2
      · exact Or.inr (Or.inr (Or.inr (Or.inl hα)))
  · rcases exList_freeVars_sub _ _ z hRow with ⟨hb, hnot⟩
    have hne : z ≠ ov0 ∧ z ≠ ov1 ∧ z ≠ ov2 ∧ z ≠ ov3 :=
      ⟨fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp)⟩
    simp only [Form.freeVars, Form.and, List.mem_append] at hb
    rcases hb with (ht | htag) | (hctx | (heo | (heb | (hcl | (hm | hrep)))))
    · exact Or.inr (Or.inl ht)
    · simp only [tagLazyRow, tagT_vars, pair3T_vars, Term.vars, List.mem_singleton] at htag
      rcases htag with rfl | rfl | rfl <;> simp at hne
    · rcases ctxRowCap_freeVars _ _ _ _ z hctx with hp | h0 | h2 | hr
      · exact Or.inl hp
      · simp [Term.vars] at h0; exact absurd h0 hne.1
      · simp [Term.vars] at h2; exact absurd h2 hne.2.2.1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hr))))
    · rcases envOk_freeVars _ _ z heo with h0 | h1
      · simp [Term.vars] at h0
      · simp [Term.vars] at h1; exact absurd h1 hne.2.1
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars envBoundBody_valid _ z heb)
      rcases this with h1 | hs
      · simp [Term.vars] at h1; exact absurd h1 hne.2.1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hs))))
    · have := hornDerivable_freeVars closeFBody_valid _ z hcl
      simp only [pairT_vars, Term.vars, List.mem_singleton, List.not_mem_nil, false_or] at this
      rcases this with (rfl | rfl) | rfl <;> simp at hne
    · have := (pairT_vars _ _ z).mp (hornDerivable_freeVars memLBody_valid _ z hm)
      rcases this with h3 | hG; simp [Term.vars] at h3; exact absurd h3 hne.2.2.2; exact Or.inr (Or.inr (Or.inl hG))
    · have := (pair3T_vars _ _ _ z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z hrep)
      rcases this with h1 | h0 | hα
      · simp [consO_vars, Term.vars] at h1
      · simp [rowOrdCount, Term.vars, term_vars_num] at h0; exact absurd h0 hne.1
      · exact Or.inr (Or.inr (Or.inr (Or.inl hα)))

/-! ### `congr`, `weak`, and `mono_s` for `paAllLeaf` and `paLazyLeaf` -/

theorem paAllLeaf_congr {Δ : List Form} {p1 t1 x1 a1 G1 α1 r1 s1 p2 t2 x2 a2 G2 α2 r2 s2 : Term}
    (hp1 : TermBelow 800 p1) (ht1 : TermBelow 800 t1) (hx1 : TermBelow 800 x1) (ha1 : TermBelow 800 a1)
    (hG1 : TermBelow 800 G1) (hα1 : TermBelow 800 α1) (hr1 : TermBelow 800 r1) (hs1 : TermBelow 800 s1)
    (hp2 : TermBelow 800 p2) (ht2 : TermBelow 800 t2) (hx2 : TermBelow 800 x2) (ha2 : TermBelow 800 a2)
    (hG2 : TermBelow 800 G2) (hα2 : TermBelow 800 α2) (hr2 : TermBelow 800 r2) (hs2 : TermBelow 800 s2)
    (ep : Prov Δ (.eq p1 p2)) (et : Prov Δ (.eq t1 t2)) (ex : Prov Δ (.eq x1 x2)) (ea : Prov Δ (.eq a1 a2))
    (eG : Prov Δ (.eq G1 G2)) (eα : Prov Δ (.eq α1 α2)) (er : Prov Δ (.eq r1 r2)) (es : Prov Δ (.eq s1 s2))
    (h : Prov Δ (paAllLeaf p1 t1 x1 a1 G1 α1 r1 s1)) : Prov Δ (paAllLeaf p2 t2 x2 a2 G2 α2 r2 s2) := by
  have step : ∀ {f : Term → Form} {u1 u2 : Term},
      (∀ u, AllBoundIn 800 906 (f u)) →
      (∀ u, (f (.var 906)).subst 906 u = f u) →
      TermBelow 800 u1 → TermBelow 800 u2 → Prov Δ (.eq u1 u2) → Prov Δ (f u1) → Prov Δ (f u2) := by
    intro f u1 u2 hB hSub hu1 hu2 heq hf1
    have hSub2 := eqSubstCtx 906 u1 u2 (f (.var 906)) (safe_of_boundIn_below (hB _) hu1) (safe_of_boundIn_below (hB _) hu2) heq (by rw [hSub u1]; exact hf1)
    rw [hSub u2] at hSub2; exact hSub2
  have h1 := step (f := fun u => paAllLeaf u t1 x1 a1 G1 α1 r1 s1) (fun u => paAllLeaf_boundIn u t1 x1 a1 G1 α1 r1 s1)
    (fun u => by simp [paAllLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 ht1, tb_sub_800 hx1, tb_sub_800 ha1, tb_sub_800 hG1, tb_sub_800 hα1, tb_sub_800 hr1, tb_sub_800 hs1]) hp1 hp2 ep h
  have h2 := step (f := fun u => paAllLeaf p2 u x1 a1 G1 α1 r1 s1) (fun u => paAllLeaf_boundIn p2 u x1 a1 G1 α1 r1 s1)
    (fun u => by simp [paAllLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 hp2, tb_sub_800 hx1, tb_sub_800 ha1, tb_sub_800 hG1, tb_sub_800 hα1, tb_sub_800 hr1, tb_sub_800 hs1]) ht1 ht2 et h1
  have h3 := step (f := fun u => paAllLeaf p2 t2 u a1 G1 α1 r1 s1) (fun u => paAllLeaf_boundIn p2 t2 u a1 G1 α1 r1 s1)
    (fun u => by simp [paAllLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 hp2, tb_sub_800 ht2, tb_sub_800 ha1, tb_sub_800 hG1, tb_sub_800 hα1, tb_sub_800 hr1, tb_sub_800 hs1]) hx1 hx2 ex h2
  have h4 := step (f := fun u => paAllLeaf p2 t2 x2 u G1 α1 r1 s1) (fun u => paAllLeaf_boundIn p2 t2 x2 u G1 α1 r1 s1)
    (fun u => by simp [paAllLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 hp2, tb_sub_800 ht2, tb_sub_800 hx2, tb_sub_800 hG1, tb_sub_800 hα1, tb_sub_800 hr1, tb_sub_800 hs1]) ha1 ha2 ea h3
  have h5 := step (f := fun u => paAllLeaf p2 t2 x2 a2 u α1 r1 s1) (fun u => paAllLeaf_boundIn p2 t2 x2 a2 u α1 r1 s1)
    (fun u => by simp [paAllLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 hp2, tb_sub_800 ht2, tb_sub_800 hx2, tb_sub_800 ha2, tb_sub_800 hα1, tb_sub_800 hr1, tb_sub_800 hs1]) hG1 hG2 eG h4
  have h6 := step (f := fun u => paAllLeaf p2 t2 x2 a2 G2 u r1 s1) (fun u => paAllLeaf_boundIn p2 t2 x2 a2 G2 u r1 s1)
    (fun u => by simp [paAllLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 hp2, tb_sub_800 ht2, tb_sub_800 hx2, tb_sub_800 ha2, tb_sub_800 hG2, tb_sub_800 hr1, tb_sub_800 hs1]) hα1 hα2 eα h5
  have h7 := step (f := fun u => paAllLeaf p2 t2 x2 a2 G2 α2 u s1) (fun u => paAllLeaf_boundIn p2 t2 x2 a2 G2 α2 u s1)
    (fun u => by simp [paAllLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 hp2, tb_sub_800 ht2, tb_sub_800 hx2, tb_sub_800 ha2, tb_sub_800 hG2, tb_sub_800 hα2, tb_sub_800 hs1]) hr1 hr2 er h6
  exact step (f := fun u => paAllLeaf p2 t2 x2 a2 G2 α2 r2 u) (fun u => paAllLeaf_boundIn p2 t2 x2 a2 G2 α2 r2 u)
    (fun u => by simp [paAllLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 hp2, tb_sub_800 ht2, tb_sub_800 hx2, tb_sub_800 ha2, tb_sub_800 hG2, tb_sub_800 hα2, tb_sub_800 hr2]) hs1 hs2 es h7

theorem paLazyLeaf_congr {Δ : List Form} {p1 t1 G1 α1 r1 s1 p2 t2 G2 α2 r2 s2 : Term}
    (hp1 : TermBelow 800 p1) (ht1 : TermBelow 800 t1) (hG1 : TermBelow 800 G1) (hα1 : TermBelow 800 α1) (hr1 : TermBelow 800 r1) (hs1 : TermBelow 800 s1)
    (hp2 : TermBelow 800 p2) (ht2 : TermBelow 800 t2) (hG2 : TermBelow 800 G2) (hα2 : TermBelow 800 α2) (hr2 : TermBelow 800 r2) (hs2 : TermBelow 800 s2)
    (ep : Prov Δ (.eq p1 p2)) (et : Prov Δ (.eq t1 t2)) (eG : Prov Δ (.eq G1 G2)) (eα : Prov Δ (.eq α1 α2)) (er : Prov Δ (.eq r1 r2)) (es : Prov Δ (.eq s1 s2))
    (h : Prov Δ (paLazyLeaf p1 t1 G1 α1 r1 s1)) : Prov Δ (paLazyLeaf p2 t2 G2 α2 r2 s2) := by
  have step : ∀ {f : Term → Form} {u1 u2 : Term},
      (∀ u, AllBoundIn 800 906 (f u)) →
      (∀ u, (f (.var 906)).subst 906 u = f u) →
      TermBelow 800 u1 → TermBelow 800 u2 → Prov Δ (.eq u1 u2) → Prov Δ (f u1) → Prov Δ (f u2) := by
    intro f u1 u2 hB hSub hu1 hu2 heq hf1
    have hSub2 := eqSubstCtx 906 u1 u2 (f (.var 906)) (safe_of_boundIn_below (hB _) hu1) (safe_of_boundIn_below (hB _) hu2) heq (by rw [hSub u1]; exact hf1)
    rw [hSub u2] at hSub2; exact hSub2
  have h1 := step (f := fun u => paLazyLeaf u t1 G1 α1 r1 s1) (fun u => paLazyLeaf_boundIn u t1 G1 α1 r1 s1)
    (fun u => by simp [paLazyLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 ht1, tb_sub_800 hG1, tb_sub_800 hα1, tb_sub_800 hr1, tb_sub_800 hs1]) hp1 hp2 ep h
  have h2 := step (f := fun u => paLazyLeaf p2 u G1 α1 r1 s1) (fun u => paLazyLeaf_boundIn p2 u G1 α1 r1 s1)
    (fun u => by simp [paLazyLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 hp2, tb_sub_800 hG1, tb_sub_800 hα1, tb_sub_800 hr1, tb_sub_800 hs1]) ht1 ht2 et h1
  have h3 := step (f := fun u => paLazyLeaf p2 t2 u α1 r1 s1) (fun u => paLazyLeaf_boundIn p2 t2 u α1 r1 s1)
    (fun u => by simp [paLazyLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 hp2, tb_sub_800 ht2, tb_sub_800 hα1, tb_sub_800 hr1, tb_sub_800 hs1]) hG1 hG2 eG h2
  have h4 := step (f := fun u => paLazyLeaf p2 t2 G2 u r1 s1) (fun u => paLazyLeaf_boundIn p2 t2 G2 u r1 s1)
    (fun u => by simp [paLazyLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 hp2, tb_sub_800 ht2, tb_sub_800 hG2, tb_sub_800 hr1, tb_sub_800 hs1]) hα1 hα2 eα h3
  have h5 := step (f := fun u => paLazyLeaf p2 t2 G2 α2 u s1) (fun u => paLazyLeaf_boundIn p2 t2 G2 α2 u s1)
    (fun u => by simp [paLazyLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 hp2, tb_sub_800 ht2, tb_sub_800 hG2, tb_sub_800 hα2, tb_sub_800 hs1]) hr1 hr2 er h4
  exact step (f := fun u => paLazyLeaf p2 t2 G2 α2 r2 u) (fun u => paLazyLeaf_boundIn p2 t2 G2 α2 r2 u)
    (fun u => by simp [paLazyLeaf_subst (Or.inr (Or.inr (Nat.le_refl 906))), Term.subst, tb_sub_800 hp2, tb_sub_800 ht2, tb_sub_800 hG2, tb_sub_800 hα2, tb_sub_800 hr2]) hs1 hs2 es h5

theorem paAllLeaf_weak {Δ : List Form} {p tag x a G0 G α r s : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (hG0 : TermBelow 800 G0) (hG : TermBelow 800 G) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hsub : Prov Δ (SubL G0 G)) (hleaf : Prov Δ (paAllLeaf p tag x a G0 α r s)) :
    Prov Δ (paAllLeaf p tag x a G α r s) := by
  have hClosed : Derives (allList [0, 1, 2, 3, 4, 5, 6, 7, 8]
      (.imp (SubL (.var 4) (.var 5))
        (.imp (paAllLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6) (.var 7) (.var 8))
              (paAllLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 5) (.var 6) (.var 7) (.var 8))))) := by
    refine allList_allI_nil _ _ (impI (impI ?_))
    have hCtx10 : CtxFreeBelow 10 [SubL (.var 4) (.var 5)] :=
      ctxFreeBelow_cons (fun z hz => by rcases subL_freeVars (.var 4) (.var 5) z hz with h | h <;> simp [Term.vars] at h <;> omega) (ctxFreeBelow_nil 10)
    have hGoal10 : AllFreeBelow 10 (paAllLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 5) (.var 6) (.var 7) (.var 8)) := fun z hz => by
      rcases paAllLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 3) (.var 5) (.var 6) (.var 7) (.var 8) z hz with h | h | h | h | h | h | h | h <;>
        simp [Term.vars] at h <;> omega
    have hAll10 : AllFreeBelow 10 (paAllLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6) (.var 7) (.var 8)) := fun z hz => by
      rcases paAllLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6) (.var 7) (.var 8) z hz with h | h | h | h | h | h | h | h <;>
        simp [Term.vars] at h <;> omega
    have hOvGe10 : ∀ (ls : List Nat), (∀ w ∈ ls, 10 ≤ w) → ∀ y ∈ ls, FreshInCtx y [SubL (.var 4) (.var 5)] ∧ y ∉ (paAllLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 5) (.var 6) (.var 7) (.var 8)).freeVars :=
      fun ls hls y hy => ⟨ctxFreeBelow_fresh hCtx10 (hls y hy), allFreeBelow_not_mem hGoal10 (hls y hy)⟩
    refine orE5_head ?_ ?_ ?_ ?_ ?_
    · -- paAllId
      refine exE_list_fresh_head [ov0, ov1] [10, 11] rfl (by decide) (by decide)
        (by decide) (by decide)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _)))))
        (hOvGe10 _ (by decide))
        (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hGoal10 (by simp at hv; omega),
          fun hm => allFreeBelow_not_mem hAll10 (by simp at hv; omega) ((mem_freeVars_or _ _).mpr (Or.inl hm))⟩) ?_
      simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and, Form.subst, tagAllId, tagT_subst, Code.pairT_subst,
        negF_subst, memL_subst, rankF_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
      refine orIL (exI_list_b [ov0, ov1] [.var 10, .var 11] _ rfl (by decide) (by decide) (by simp [tbV8])
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _))))) ?_)
      simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, Form.subst, tagAllId, tagT_subst, Code.pairT_subst,
        negF_subst, memL_subst, rankF_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
      exact andI (andEL assumeHead) (andI (andEL (andER assumeHead))
        (andI (subL_mem (termBelow_exF (tbV8 2) (tbV8 10)) (tbV8 4) (tbV8 5) (weakHead assumeHead) (andEL (andER (andER assumeHead))))
          (andER (andER (andER assumeHead)))))
    · -- paAllGen (does not depend on G)
      exact orIR (orIL assumeHead)
    · -- paAllDist
      refine exE_list_fresh_head [ov0, ov1, ov2, ov3, ov4, ov5] [10, 11, 12, 13, 14, 15] rfl (by decide) (by decide)
        (by decide) (by decide)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _)
          (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _)
            (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _)
              (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (repeatOmegaO_boundIn _ _ _)))))))))))))
        (hOvGe10 _ (by decide))
        (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hGoal10 (by simp at hv; omega),
          fun hm => allFreeBelow_not_mem hAll10 (by simp at hv; omega) ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inl hm))))))⟩) ?_
      simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and, subst_le, Form.subst, tagAllDist, tagT_subst, Code.pairT_subst, consT_subst,
        memL_subst, formOk_subst, negF_subst, rankF_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
      refine orIR (orIR (orIL (exI_list_b [ov0, ov1, ov2, ov3, ov4, ov5] [.var 10, .var 11, .var 12, .var 13, .var 14, .var 15] _ rfl (by decide) (by decide) (by simp [tbV8])
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _)
          (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _)
            (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _)
              (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (repeatOmegaO_boundIn _ _ _))))))))))))) ?_)))
      simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, subst_le, Form.subst, tagAllDist, tagT_subst, Code.pairT_subst, consT_subst,
        memL_subst, formOk_subst, negF_subst, rankF_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
      exact andI (andEL assumeHead)
        (andI (subL_mem (termBelow_exF (tbV8 2) (termBelow_andF (tbV8 10) (tbV8 12))) (tbV8 4) (tbV8 5) (weakHead assumeHead) (andEL (andER assumeHead)))
        (andI (subL_mem (termBelow_exF (tbV8 2) (tbV8 11)) (tbV8 4) (tbV8 5) (weakHead assumeHead) (andEL (andER (andER assumeHead))))
              (andER (andER (andER assumeHead)))))
    · -- paAllVac
      refine exE_list_fresh_head [ov0, ov1, ov2, ov3] [10, 11, 12, 13] rfl (by decide) (by decide)
        (by decide) (by decide)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (envOk_boundIn _ _) (allBoundIn_and (notFreeFO_boundIn _ _)
          (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _))))))))
        (hOvGe10 _ (by decide))
        (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hGoal10 (by simp at hv; omega),
          fun hm => allFreeBelow_not_mem hAll10 (by simp at hv; omega) ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inl hm))))))))⟩) ?_
      simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and, Form.subst, tagAllVac, tagT_subst, Code.pairT_subst,
        envOk_subst, notFreeFO_subst, closeF_subst, memL_subst, rankF_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
      refine orIR (orIR (orIR (orIL (exI_list_b [ov0, ov1, ov2, ov3] [.var 10, .var 11, .var 12, .var 13] _ rfl (by decide) (by decide) (by simp [tbV8])
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (envOk_boundIn _ _) (allBoundIn_and (notFreeFO_boundIn _ _)
          (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _)))))))) ?_))))
      simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, Form.subst, tagAllVac, tagT_subst, Code.pairT_subst,
        envOk_subst, notFreeFO_subst, closeF_subst, memL_subst, rankF_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
      exact andI (andEL assumeHead) (andI (andEL (andER assumeHead)) (andI (andEL (andER (andER assumeHead)))
        (andI (andEL (andER (andER (andER assumeHead)))) (andI (andEL (andER (andER (andER (andER assumeHead)))))
        (andI (subL_mem (tbV8 12) (tbV8 4) (tbV8 5) (weakHead assumeHead) (andEL (andER (andER (andER (andER (andER assumeHead)))))))
              (andER (andER (andER (andER (andER (andER assumeHead)))))))))))
    · -- paAllInd
      refine exE_list_fresh_head [ov0, ov1, ov2, ov3, ov4, ov5, ov6, ov7, ov8] [10, 11, 12, 13, 14, 15, 16, 17, 18] rfl (by decide) (by decide)
        (by decide) (by decide)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
          (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _)
            (allBoundIn_and (safeSubstO_boundIn _ _ _) (allBoundIn_and (substFO_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _)
              (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _)
                (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_eq _ _ _ _))))))))))))))
        (hOvGe10 _ (by decide))
        (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hGoal10 (by simp at hv; omega),
          fun hm => allFreeBelow_not_mem hAll10 (by simp at hv; omega) ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inr hm))))))))⟩) ?_
      simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and, subst_le, Form.subst, tagAllInd, tagT_subst, Code.pairT_subst, consT_subst,
        envOk_subst, closeF_subst, safeSubstO_subst, substFO_subst, instF_subst, memL_subst, rankF_subst, Term.subst, ↓reduceIte, if_neg]
      refine orIR (orIR (orIR (orIR (exI_list_b [ov0, ov1, ov2, ov3, ov4, ov5, ov6, ov7, ov8] [.var 10, .var 11, .var 12, .var 13, .var 14, .var 15, .var 16, .var 17, .var 18] _ rfl (by decide) (by decide) (by simp [tbV8])
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
          (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _)
            (allBoundIn_and (safeSubstO_boundIn _ _ _) (allBoundIn_and (substFO_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _)
              (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _)
                (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_eq _ _ _ _)))))))))))))) ?_))))
      simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, subst_le, Form.subst, tagAllInd, tagT_subst, Code.pairT_subst, consT_subst,
        envOk_subst, closeF_subst, safeSubstO_subst, substFO_subst, instF_subst, memL_subst, rankF_subst, Term.subst, ↓reduceIte, if_neg]
      refine andI (andEL assumeHead) (andI (andEL (andER assumeHead)) (andI (andEL (andER (andER assumeHead)))
        (andI (andEL (andER (andER (andER assumeHead)))) (andI (andEL (andER (andER (andER (andER assumeHead)))))
        (andI (andEL (andER (andER (andER (andER (andER assumeHead))))))
        (andI (andEL (andER (andER (andER (andER (andER (andER assumeHead)))))))
        (andI (andEL (andER (andER (andER (andER (andER (andER (andER assumeHead))))))))
        (andI (andEL (andER (andER (andER (andER (andER (andER (andER (andER assumeHead))))))))) ?_))))))))
      exact andI (subL_mem (tbV8 15) (tbV8 4) (tbV8 5) (weakHead assumeHead) (andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER assumeHead)))))))))))
        (andI (subL_mem (termBelow_exF (tbV8 2) (termBelow_andF (tbV8 3) (tbV8 14))) (tbV8 4) (tbV8 5) (weakHead assumeHead) (andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER assumeHead))))))))))))
              (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER assumeHead))))))))))))
  have hi := instList (Γ := Δ) [0, 1, 2, 3, 4, 5, 6, 7, 8] [906, 907, 908, 909, 910, 911, 912, 913, 914]
    [p, tag, x, a, G0, G, α, r, s] hClosed rfl rfl (by decide) (by decide)
    (by decide) (by decide)
    (by simp [hp, htag, hx, ha, hG0, hG, hα, hr, hs])
    (allBoundIn_imp (subL_boundIn _ _) (allBoundIn_imp (paAllLeaf_boundIn _ _ _ _ _ _ _ _) (paAllLeaf_boundIn _ _ _ _ _ _ _ _)))
  simp (disch := first | omega | decide | (left; decide) | (right; decide) | (right; right; decide)) only [substVars, substTerms, Form.subst,
    subL_subst, paAllLeaf_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 htag, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hG0, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr] at hi
  exact impE (impE hi hsub) hleaf

theorem paLazyLeaf_weak {Δ : List Form} {p tag G0 G α r s : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hG0 : TermBelow 800 G0) (hG : TermBelow 800 G)
    (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hsub : Prov Δ (SubL G0 G)) (hleaf : Prov Δ (paLazyLeaf p tag G0 α r s)) :
    Prov Δ (paLazyLeaf p tag G α r s) := by
  have hClosed : Derives (allList [0, 1, 2, 3, 4, 5, 6]
      (.imp (SubL (.var 2) (.var 3))
        (.imp (paLazyLeaf (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 6))
              (paLazyLeaf (.var 0) (.var 1) (.var 3) (.var 4) (.var 5) (.var 6))))) := by
    refine allList_allI_nil _ _ (impI (impI ?_))
    have hCtx10 : CtxFreeBelow 10 [SubL (.var 2) (.var 3)] :=
      ctxFreeBelow_cons (fun z hz => by rcases subL_freeVars (.var 2) (.var 3) z hz with h | h <;> simp [Term.vars] at h <;> omega) (ctxFreeBelow_nil 10)
    have hGoal10 : AllFreeBelow 10 (paLazyLeaf (.var 0) (.var 1) (.var 3) (.var 4) (.var 5) (.var 6)) := fun z hz => by
      rcases paLazyLeaf_freeVars (.var 0) (.var 1) (.var 3) (.var 4) (.var 5) (.var 6) z hz with h | h | h | h | h | h <;>
        simp [Term.vars] at h <;> omega
    have hAll10 : AllFreeBelow 10 (paLazyLeaf (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 6)) := fun z hz => by
      rcases paLazyLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 6) z hz with h | h | h | h | h | h <;>
        simp [Term.vars] at h <;> omega
    have hOvGe10 : ∀ (ls : List Nat), (∀ w ∈ ls, 10 ≤ w) → ∀ y ∈ ls, FreshInCtx y [SubL (.var 2) (.var 3)] ∧ y ∉ (paLazyLeaf (.var 0) (.var 1) (.var 3) (.var 4) (.var 5) (.var 6)).freeVars :=
      fun ls hls y hy => ⟨ctxFreeBelow_fresh hCtx10 (hls y hy), allFreeBelow_not_mem hGoal10 (hls y hy)⟩
    refine orE2_head ?_ ?_
    · refine exE_list_fresh_head [ov0, ov1, ov2] [10, 11, 12] rfl (by decide) (by decide)
        (by decide) (by decide)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (negF_boundIn _ _)
          (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _)))))))
        (hOvGe10 _ (by decide))
        (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hGoal10 (by simp at hv; omega),
          fun hm => allFreeBelow_not_mem hAll10 (by simp at hv; omega) ((mem_freeVars_or _ _).mpr (Or.inl hm))⟩) ?_
      simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and, Form.subst, tagLazyId, tagT_subst,
        formOk_subst, negF_subst, memL_subst, rankF_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
      refine orIL (exI_list_b [ov0, ov1, ov2] [.var 10, .var 11, .var 12] _ rfl (by decide) (by decide) (by simp [tbV8])
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (negF_boundIn _ _)
          (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _))))))) ?_)
      simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, Form.subst, tagLazyId, tagT_subst,
        formOk_subst, negF_subst, memL_subst, rankF_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
      exact andI (andEL assumeHead) (andI (andEL (andER assumeHead)) (andI (andEL (andER (andER assumeHead)))
        (andI (subL_mem (tbV8 10) (tbV8 2) (tbV8 3) (weakHead assumeHead) (andEL (andER (andER (andER assumeHead)))))
        (andI (subL_mem (tbV8 11) (tbV8 2) (tbV8 3) (weakHead assumeHead) (andEL (andER (andER (andER (andER assumeHead))))))
              (andER (andER (andER (andER (andER assumeHead)))))))))
    · refine exE_list_fresh_head [ov0, ov1, ov2, ov3] [10, 11, 12, 13] rfl (by decide) (by decide)
        (by decide) (by decide)
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (ctxRowCap_boundIn _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
          (allBoundIn_and (envBound_boundIn _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (repeatOmegaO_boundIn _ _ _)))))))
        (hOvGe10 _ (by decide))
        (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hGoal10 (by simp at hv; omega),
          fun hm => allFreeBelow_not_mem hAll10 (by simp at hv; omega) ((mem_freeVars_or _ _).mpr (Or.inr hm))⟩) ?_
      simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and, Form.subst, tagLazyRow, tagT_subst, pair3T_subst, consO_subst, rowOrdCount_subst,
        ctxRowCap_subst, envOk_subst, envBound_subst, closeF_subst, memL_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
      refine orIR (exI_list_b [ov0, ov1, ov2, ov3] [.var 10, .var 11, .var 12, .var 13] _ rfl (by decide) (by decide) (by simp [tbV8])
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (ctxRowCap_boundIn _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
          (allBoundIn_and (envBound_boundIn _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (repeatOmegaO_boundIn _ _ _))))))) ?_)
      simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, Form.subst, tagLazyRow, tagT_subst, pair3T_subst, consO_subst, rowOrdCount_subst,
        ctxRowCap_subst, envOk_subst, envBound_subst, closeF_subst, memL_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
      exact andI (andEL assumeHead) (andI (andEL (andER assumeHead)) (andI (andEL (andER (andER assumeHead)))
        (andI (andEL (andER (andER (andER assumeHead)))) (andI (andEL (andER (andER (andER (andER assumeHead)))))
        (andI (subL_mem (tbV8 13) (tbV8 2) (tbV8 3) (weakHead assumeHead) (andEL (andER (andER (andER (andER (andER assumeHead)))))))
              (andER (andER (andER (andER (andER (andER assumeHead)))))))))))
  have hi := instList (Γ := Δ) [0, 1, 2, 3, 4, 5, 6] [906, 907, 908, 909, 910, 911, 912]
    [p, tag, G0, G, α, r, s] hClosed rfl rfl (by decide) (by decide)
    (by decide) (by decide)
    (by simp [hp, htag, hG0, hG, hα, hr, hs])
    (allBoundIn_imp (subL_boundIn _ _) (allBoundIn_imp (paLazyLeaf_boundIn _ _ _ _ _ _) (paLazyLeaf_boundIn _ _ _ _ _ _)))
  simp (disch := first | omega | decide | (left; decide) | (right; decide) | (right; right; decide)) only [substVars, substTerms, Form.subst,
    subL_subst, paLazyLeaf_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 htag, tb_sub_800 hG0, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr] at hi
  exact impE (impE hi hsub) hleaf

theorem paAllLeaf_mono_s {Δ : List Form} {p tag x a G α r s1 s2 : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (hG : TermBelow 800 G) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs1 : TermBelow 800 s1) (hs2 : TermBelow 800 s2)
    (hle : Prov Δ (.le s1 s2)) (hleaf : Prov Δ (paAllLeaf p tag x a G α r s1)) :
    Prov Δ (paAllLeaf p tag x a G α r s2) := by
  have hClosed : Derives (allList [0, 1, 2, 3, 4, 5, 6, 7, 8]
      (.imp (.le (.var 7) (.var 8))
        (.imp (paAllLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7))
              (paAllLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 8))))) := by
    refine allList_allI_nil _ _ (impI (impI ?_))
    have hCtx10 : CtxFreeBelow 10 [.le (.var 7) (.var 8)] :=
      ctxFreeBelow_cons (allFreeBelow_le (termBelow_var (by omega)) (termBelow_var (by omega))) (ctxFreeBelow_nil 10)
    have hGoal10 : AllFreeBelow 10 (paAllLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 8)) := fun z hz => by
      rcases paAllLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 8) z hz with h | h | h | h | h | h | h | h <;>
        simp [Term.vars] at h <;> omega
    have hAll10 : AllFreeBelow 10 (paAllLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)) := fun z hz => by
      rcases paAllLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) z hz with h | h | h | h | h | h | h | h <;>
        simp [Term.vars] at h <;> omega
    have hOvGe10 : ∀ (ls : List Nat), (∀ w ∈ ls, 10 ≤ w) → ∀ y ∈ ls, FreshInCtx y [.le (.var 7) (.var 8)] ∧ y ∉ (paAllLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 8)).freeVars :=
      fun ls hls y hy => ⟨ctxFreeBelow_fresh hCtx10 (hls y hy), allFreeBelow_not_mem hGoal10 (hls y hy)⟩
    refine orE5_head (orIL assumeHead) ?_ (orIR (orIR (orIL assumeHead))) (orIR (orIR (orIR (orIL assumeHead)))) (orIR (orIR (orIR (orIR assumeHead))))
    refine exE_list_fresh_head [ov0, ov1, ov2, ov3] [10, 11, 12, 13] rfl (by decide) (by decide)
      (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (ctxRowCap_boundIn _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
        (allBoundIn_and (envBound_boundIn _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (addO_boundIn _ _ _)))))))
      (hOvGe10 _ (by decide))
      (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hGoal10 (by simp at hv; omega),
        fun hm => allFreeBelow_not_mem hAll10 (by simp at hv; omega) ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inl hm))))⟩) ?_
    simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and, Form.subst, tagAllGen, tagT_subst, pair3T_subst, consT_subst, rowOrdCount_subst,
      ctxRowCap_subst, envOk_subst, envBound_subst, closeF_subst, repeatOmegaO_subst, addO_subst, Term.subst, ↓reduceIte, if_neg]
    refine orIR (orIL (exI_list_b [ov0, ov1, ov2, ov3] [.var 10, .var 11, .var 12, .var 13] _ rfl (by decide) (by decide) (by simp [tbV8])
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (ctxRowCap_boundIn _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
        (allBoundIn_and (envBound_boundIn _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (addO_boundIn _ _ _))))))) ?_))
    simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, Form.subst, tagAllGen, tagT_subst, pair3T_subst, consT_subst, rowOrdCount_subst,
      ctxRowCap_subst, envOk_subst, envBound_subst, closeF_subst, repeatOmegaO_subst, addO_subst, Term.subst, ↓reduceIte, if_neg]
    exact andI (andEL assumeHead) (andI (andEL (andER assumeHead)) (andI (andEL (andER (andER assumeHead)))
      (andI (envBound_mono (tbV8 11) (tbV8 7) (tbV8 8) (andEL (andER (andER (andER assumeHead)))) (weakHead assumeHead))
            (andER (andER (andER (andER assumeHead)))))))
  have hi := instList (Γ := Δ) [0, 1, 2, 3, 4, 5, 6, 7, 8] [906, 907, 908, 909, 910, 911, 912, 913, 914]
    [p, tag, x, a, G, α, r, s1, s2] hClosed rfl rfl (by decide) (by decide)
    (by decide) (by decide)
    (by simp [hp, htag, hx, ha, hG, hα, hr, hs1, hs2])
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (paAllLeaf_boundIn _ _ _ _ _ _ _ _) (paAllLeaf_boundIn _ _ _ _ _ _ _ _)))
  simp (disch := first | omega | decide | (left; decide) | (right; decide) | (right; right; decide)) only [substVars, substTerms, Form.subst, subst_le,
    paAllLeaf_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 htag, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs1] at hi
  exact impE (impE hi hle) hleaf

theorem paLazyLeaf_mono_s {Δ : List Form} {p tag G α r s1 s2 : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hG : TermBelow 800 G) (hα : TermBelow 800 α) (hr : TermBelow 800 r)
    (hs1 : TermBelow 800 s1) (hs2 : TermBelow 800 s2)
    (hle : Prov Δ (.le s1 s2)) (hleaf : Prov Δ (paLazyLeaf p tag G α r s1)) :
    Prov Δ (paLazyLeaf p tag G α r s2) := by
  have hClosed : Derives (allList [0, 1, 2, 3, 4, 5, 6]
      (.imp (.le (.var 5) (.var 6))
        (.imp (paLazyLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
              (paLazyLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6))))) := by
    refine allList_allI_nil _ _ (impI (impI ?_))
    have hCtx10 : CtxFreeBelow 10 [.le (.var 5) (.var 6)] :=
      ctxFreeBelow_cons (allFreeBelow_le (termBelow_var (by omega)) (termBelow_var (by omega))) (ctxFreeBelow_nil 10)
    have hGoal10 : AllFreeBelow 10 (paLazyLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6)) := fun z hz => by
      rcases paLazyLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6) z hz with h | h | h | h | h | h <;>
        simp [Term.vars] at h <;> omega
    have hAll10 : AllFreeBelow 10 (paLazyLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) := fun z hz => by
      rcases paLazyLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) z hz with h | h | h | h | h | h <;>
        simp [Term.vars] at h <;> omega
    have hOvGe10 : ∀ (ls : List Nat), (∀ w ∈ ls, 10 ≤ w) → ∀ y ∈ ls, FreshInCtx y [.le (.var 5) (.var 6)] ∧ y ∉ (paLazyLeaf (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 6)).freeVars :=
      fun ls hls y hy => ⟨ctxFreeBelow_fresh hCtx10 (hls y hy), allFreeBelow_not_mem hGoal10 (hls y hy)⟩
    refine orE2_head (orIL assumeHead) ?_
    refine exE_list_fresh_head [ov0, ov1, ov2, ov3] [10, 11, 12, 13] rfl (by decide) (by decide)
      (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (ctxRowCap_boundIn _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
        (allBoundIn_and (envBound_boundIn _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (repeatOmegaO_boundIn _ _ _)))))))
      (hOvGe10 _ (by decide))
      (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hGoal10 (by simp at hv; omega),
        fun hm => allFreeBelow_not_mem hAll10 (by simp at hv; omega) ((mem_freeVars_or _ _).mpr (Or.inr hm))⟩) ?_
    simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and, Form.subst, tagLazyRow, tagT_subst, pair3T_subst, consO_subst, rowOrdCount_subst,
      ctxRowCap_subst, envOk_subst, envBound_subst, closeF_subst, memL_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
    refine orIR (exI_list_b [ov0, ov1, ov2, ov3] [.var 10, .var 11, .var 12, .var 13] _ rfl (by decide) (by decide) (by simp [tbV8])
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (ctxRowCap_boundIn _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
        (allBoundIn_and (envBound_boundIn _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (repeatOmegaO_boundIn _ _ _))))))) ?_)
    simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, Form.subst, tagLazyRow, tagT_subst, pair3T_subst, consO_subst, rowOrdCount_subst,
      ctxRowCap_subst, envOk_subst, envBound_subst, closeF_subst, memL_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
    exact andI (andEL assumeHead) (andI (andEL (andER assumeHead)) (andI (andEL (andER (andER assumeHead)))
      (andI (envBound_mono (tbV8 11) (tbV8 5) (tbV8 6) (andEL (andER (andER (andER assumeHead)))) (weakHead assumeHead))
            (andER (andER (andER (andER assumeHead)))))))
  have hi := instList (Γ := Δ) [0, 1, 2, 3, 4, 5, 6] [906, 907, 908, 909, 910, 911, 912]
    [p, tag, G, α, r, s1, s2] hClosed rfl rfl (by decide) (by decide)
    (by decide) (by decide)
    (by simp [hp, htag, hG, hα, hr, hs1, hs2])
    (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (paLazyLeaf_boundIn _ _ _ _ _ _) (paLazyLeaf_boundIn _ _ _ _ _ _)))
  simp (disch := first | omega | decide | (left; decide) | (right; decide) | (right; right; decide)) only [substVars, substTerms, Form.subst, subst_le,
    paLazyLeaf_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 htag, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs1] at hi
  exact impE (impE hi hle) hleaf

/-- The concrete `BuchholzOracle` embedding `StairCore.ObjectCon` PA Hilbert proofs. -/
def paOracle : BuchholzOracle where
  AllLeaf := paAllLeaf
  LazyLeaf := paLazyLeaf
  allLeaf_boundIn := paAllLeaf_boundIn
  lazyLeaf_boundIn := paLazyLeaf_boundIn
  allLeaf_subst := paAllLeaf_subst
  lazyLeaf_subst := paLazyLeaf_subst
  allLeaf_freeVars := paAllLeaf_freeVars
  lazyLeaf_freeVars := paLazyLeaf_freeVars
  allLeaf_congr := paAllLeaf_congr
  lazyLeaf_congr := paLazyLeaf_congr
  allLeaf_weak := paAllLeaf_weak
  lazyLeaf_weak := paLazyLeaf_weak
  allLeaf_mono_s := paAllLeaf_mono_s
  lazyLeaf_mono_s := paLazyLeaf_mono_s

/-! ## 4. Direct Oracle Introduction Helpers -/

theorem paOracle_allLeaf_id {Δ : List Form} {p x a na k Γ α r s : Term}
    (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hna : TermBelow 800 na) (hk : TermBelow 800 k)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α)
    (hneg : Prov Δ (NegF a na)) (hmem : Prov Δ (MemL (exF x na) Γ))
    (hrk : Prov Δ (RankF (allF x a) k)) (hrep : Prov Δ (RepeatOmegaO zeroO (.add (.mul (.num 4) k) (.num 1)) α)) :
    Prov Δ (paOracle.AllLeaf p (tagAllId (allF x a)) x a Γ α r s) := by
  refine orIL (exI_list_b [ov0, ov1] [na, k] _ rfl (by decide) (by decide) (by simp [hna, hk])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _))))) ?_)
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, Form.subst, tagAllId, tagT_subst, Code.pairT_subst,
    negF_subst, memL_subst, rankF_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hna, tb_sub_800 hG, tb_sub_800 hα]
  exact andI (eqRefl _) (andI hneg (andI hmem (andI hrk hrep)))

theorem paOracle_allLeaf_gen {Δ : List Form} {p j env p_o ωj x a Γ α r s : Term}
    (hp : TermBelow 800 p) (hj : TermBelow 800 j) (henv : TermBelow 800 env) (hpo : TermBelow 800 p_o) (hωj : TermBelow 800 ωj)
    (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hctx : Prov Δ (CtxRowCap p j p_o r)) (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero (consL (bindVar x) env) p_o a))
    (hrep : Prov Δ (RepeatOmegaO oneO (rowOrdCount j) ωj)) (hadd : Prov Δ (AddO ωj oneO α)) :
    Prov Δ (paOracle.AllLeaf p (tagAllGen j env p_o) x a Γ α r s) := by
  refine orIR (orIL (exI_list_b [ov0, ov1, ov2, ov3] [j, env, p_o, ωj] _ rfl (by decide) (by decide) (by simp [hj, henv, hpo, hωj])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (ctxRowCap_boundIn _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
      (allBoundIn_and (envBound_boundIn _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (addO_boundIn _ _ _))))))) ?_))
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, Form.subst, tagAllGen, tagT_subst, pair3T_subst, consT_subst, rowOrdCount_subst,
    ctxRowCap_subst, envOk_subst, envBound_subst, closeF_subst, repeatOmegaO_subst, addO_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 hj, tb_sub_800 henv, tb_sub_800 hpo, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs]
  exact andI (eqRefl _) (andI hctx (andI heo (andI heb (andI hcl (andI hrep hadd)))))

theorem paOracle_allLeaf_dist {Δ : List Form} {p x a a' na' nb' kp kq m Γ α r s : Term}
    (hx : TermBelow 800 x) (ha : TermBelow 800 a) (ha' : TermBelow 800 a') (hna' : TermBelow 800 na') (hnb' : TermBelow 800 nb')
    (hkp : TermBelow 800 kp) (hkq : TermBelow 800 kq) (hm : TermBelow 800 m) (hG : TermBelow 800 Γ) (hα : TermBelow 800 α)
    (hm1 : Prov Δ (MemL (exF x (andF a' nb')) Γ)) (hm2 : Prov Δ (MemL (exF x na') Γ))
    (ho1 : Prov Δ (FormOk (consL x nilL) a')) (ho2 : Prov Δ (FormOk (consL x nilL) na')) (ho3 : Prov Δ (FormOk (consL x nilL) nb'))
    (hn1 : Prov Δ (NegF a' na')) (hn2 : Prov Δ (NegF a nb'))
    (hr1 : Prov Δ (RankF a' kp)) (hr2 : Prov Δ (RankF a kq)) (hl1 : Prov Δ (.le kp m)) (hl2 : Prov Δ (.le kq m))
    (hrep : Prov Δ (RepeatOmegaO zeroO (.add (.mul (.num 4) m) (.num 8)) α)) :
    Prov Δ (paOracle.AllLeaf p (tagAllDist a' na' nb') x a Γ α r s) := by
  refine orIR (orIR (orIL (exI_list_b [ov0, ov1, ov2, ov3, ov4, ov5] [a', na', nb', kp, kq, m] _ rfl (by decide) (by decide)
    (by simp [ha', hna', hnb', hkp, hkq, hm])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _)
      (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _)
        (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _)
          (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (repeatOmegaO_boundIn _ _ _))))))))))))) ?_)))
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, subst_le, Form.subst, tagAllDist, tagT_subst, Code.pairT_subst, consT_subst,
    memL_subst, formOk_subst, negF_subst, rankF_subst, repeatOmegaO_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 ha', tb_sub_800 hna', tb_sub_800 hnb', tb_sub_800 hkp, tb_sub_800 hkq, tb_sub_800 hG, tb_sub_800 hα]
  exact andI (eqRefl _) (andI hm1 (andI hm2 (andI ho1 (andI ho2 (andI ho3 (andI hn1 (andI hn2 (andI hr1 (andI hr2 (andI hl1 (andI hl2 hrep)))))))))))

theorem paOracle_allLeaf_vac {Δ : List Form} {p env p_o x a na k Γ α r s : Term}
    (henv : TermBelow 800 env) (hpo : TermBelow 800 p_o) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (hna : TermBelow 800 na) (hk : TermBelow 800 k) (hG : TermBelow 800 Γ) (hα : TermBelow 800 α)
    (heo : Prov Δ (EnvOk nilL env)) (hnf : Prov Δ (NotFreeFO x p_o))
    (hc0 : Prov Δ (CloseF .zero env p_o a)) (hc1 : Prov Δ (CloseF (.num 1) env p_o na))
    (hmem : Prov Δ (MemL na Γ)) (hrk : Prov Δ (RankF a k))
    (hrep : Prov Δ (RepeatOmegaO zeroO (.add (.mul (.num 4) k) (.num 3)) α)) :
    Prov Δ (paOracle.AllLeaf p (tagAllVac env p_o) x a Γ α r s) := by
  refine orIR (orIR (orIR (orIL (exI_list_b [ov0, ov1, ov2, ov3] [env, p_o, na, k] _ rfl (by decide) (by decide)
    (by simp [henv, hpo, hna, hk])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (envOk_boundIn _ _) (allBoundIn_and (notFreeFO_boundIn _ _)
      (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _)))))))) ?_))))
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, Form.subst, tagAllVac, tagT_subst, Code.pairT_subst,
    envOk_subst, notFreeFO_subst, closeF_subst, memL_subst, rankF_subst, repeatOmegaO_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 henv, tb_sub_800 hpo, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hna, tb_sub_800 hG, tb_sub_800 hα]
  exact andI (eqRefl _) (andI heo (andI hnf (andI hc0 (andI hc1 (andI hmem (andI hrk hrep))))))

theorem paOracle_allLeaf_ind {Δ : List Form} {p ctx cap env p_o r_o x a na nr na0 k Γ α r s : Term}
    (hp : TermBelow 800 p) (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap) (henv : TermBelow 800 env)
    (hpo : TermBelow 800 p_o) (hro : TermBelow 800 r_o) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (hna : TermBelow 800 na) (hnr : TermBelow 800 nr) (hna0 : TermBelow 800 na0) (hk : TermBelow 800 k)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (heo : Prov Δ (EnvOk nilL env))
    (hc0 : Prov Δ (CloseF .zero (consL (bindVar x) env) p_o a))
    (hc1 : Prov Δ (CloseF (.num 1) (consL (bindVar x) env) p_o na))
    (hc2 : Prov Δ (CloseF (.num 1) (consL (bindVar x) env) r_o nr))
    (hss : Prov Δ (SafeSubstO x (tsO (tvO x)) p_o)) (hsf : Prov Δ (SubstFO x (tsO (tvO x)) p_o r_o))
    (hi0 : Prov Δ (InstF x .zero na na0)) (hm1 : Prov Δ (MemL na0 Γ)) (hm2 : Prov Δ (MemL (exF x (andF a nr)) Γ))
    (hrk : Prov Δ (RankF a k)) (hkle : Prov Δ (.le (.add (.mul (.num 4) k) (.num 4)) cap)) (heα : Prov Δ (.eq α omegaO)) :
    Prov Δ (paOracle.AllLeaf p (tagAllInd env p_o r_o) x a Γ α r s) := by
  refine orIR (orIR (orIR (orIR (exI_list_b [ov0, ov1, ov2, ov3, ov4, ov5, ov6, ov7, ov8] [env, p_o, r_o, na, nr, na0, k, ctx, cap] _
    rfl (by decide) (by decide) (by simp [henv, hpo, hro, hna, hnr, hna0, hk, hctx, hcap])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
      (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _)
        (allBoundIn_and (safeSubstO_boundIn _ _ _) (allBoundIn_and (substFO_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _)
          (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _)
            (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_eq _ _ _ _)))))))))))))) ?_))))
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, subst_le, Form.subst, tagAllInd, tagT_subst, Code.pairT_subst, consT_subst,
    envOk_subst, closeF_subst, safeSubstO_subst, substFO_subst, instF_subst, memL_subst, rankF_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 hctx, tb_sub_800 henv, tb_sub_800 hpo, tb_sub_800 hro,
    tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hna, tb_sub_800 hnr, tb_sub_800 hna0, tb_sub_800 hk, tb_sub_800 hG, tb_sub_800 hα]
  exact andI (eqRefl _) (andI hep (andI heo (andI hc0 (andI hc1 (andI hc2 (andI hss (andI hsf (andI hi0 (andI hm1 (andI hm2 (andI hrk (andI hkle heα))))))))))))

theorem paOracle_lazyLeaf_id {Δ : List Form} {p f nf k Γ α r s : Term}
    (hf : TermBelow 800 f) (hnf : TermBelow 800 nf) (hk : TermBelow 800 k) (hG : TermBelow 800 Γ) (hα : TermBelow 800 α)
    (hok : Prov Δ (FormOk nilL f)) (hneg : Prov Δ (NegF f nf)) (hm1 : Prov Δ (MemL f Γ)) (hm2 : Prov Δ (MemL nf Γ))
    (hrk : Prov Δ (RankF f k)) (hrep : Prov Δ (RepeatOmegaO zeroO (.add (.mul (.num 4) k) (.num 2)) α)) :
    Prov Δ (paOracle.LazyLeaf p (tagLazyId f) Γ α r s) := by
  refine orIL (exI_list_b [ov0, ov1, ov2] [f, nf, k] _ rfl (by decide) (by decide) (by simp [hf, hnf, hk])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (negF_boundIn _ _)
      (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _))))))) ?_)
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, Form.subst, tagLazyId, tagT_subst,
    formOk_subst, negF_subst, memL_subst, rankF_subst, repeatOmegaO_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hf, tb_sub_800 hnf, tb_sub_800 hG, tb_sub_800 hα]
  exact andI (eqRefl _) (andI hok (andI hneg (andI hm1 (andI hm2 (andI hrk hrep)))))

theorem paOracle_lazyLeaf_row {Δ : List Form} {p i env p_o f Γ α r s : Term}
    (hp : TermBelow 800 p) (hi : TermBelow 800 i) (henv : TermBelow 800 env) (hpo : TermBelow 800 p_o) (hf : TermBelow 800 f)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hctx : Prov Δ (CtxRowCap p i p_o r)) (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ)) (hrep : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) :
    Prov Δ (paOracle.LazyLeaf p (tagLazyRow i env p_o) Γ α r s) := by
  refine orIR (exI_list_b [ov0, ov1, ov2, ov3] [i, env, p_o, f] _ rfl (by decide) (by decide) (by simp [hi, henv, hpo, hf])
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (ctxRowCap_boundIn _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
      (allBoundIn_and (envBound_boundIn _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (repeatOmegaO_boundIn _ _ _))))))) ?_)
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, Form.subst, tagLazyRow, tagT_subst, pair3T_subst, consO_subst, rowOrdCount_subst,
    ctxRowCap_subst, envOk_subst, envBound_subst, closeF_subst, memL_subst, repeatOmegaO_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 hi, tb_sub_800 henv, tb_sub_800 hpo, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs]
  exact andI (eqRefl _) (andI hctx (andI heo (andI heb (andI hcl (andI hmem hrep)))))

end PAKit.Buchholz
