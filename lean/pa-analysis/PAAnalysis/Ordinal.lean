/-!
# Cantor Normal Form Ordinals `< ε₀`, Buchholz–Wainer Fundamental Sequences, `H_α`, and `F_α`

Shared ordinal foundation (`import Init` only) used by both:
- `PAOrdinalAnalysis` (Gentzen–Buchholz `< ε₀` cut-elimination and Σ₁ bounding for PA), and
- `WormEngine` (Beklemishev/Kapila worm ordinal termination and `LEMMA G` Hardy growth).

Conventions match Buchholz–Wainer (1987, pp. 180–181) and Kapila (`hexagon:2611.00281v1`, §A.1–A.3):
- `RawE0.cons e r` denotes `ω^e + r`, with non-increasing exponents in `isCNF`.
- Fundamental sequences `α[n]`:
  - `0[n] = 0`
  - `(ρ + 1)[n] = ρ`
  - `(ρ + ω^(γ + 1))[n] = ρ + ω^γ · (n + 1)`
  - `(ρ + ω^δ)[n] = ρ + ω^(δ[n])` for limit `δ`.
- `H_0(x) = x`, `H_{α+1}(x) = H_α(x + 1)`, `H_λ(x) = H_{λ[x]}(x)`.
- `F_0(x) = x + 1`, `F_{α+1}(x) = F_α^{[x + 1]}(x)`, `F_λ(x) = F_{λ[x]}(x)`.
-/
set_option autoImplicit false

namespace BeeperPA.Ordinal

inductive RawE0 where
  | zero : RawE0
  | cons : RawE0 → RawE0 → RawE0
  deriving DecidableEq, Repr

namespace RawE0

def ltb : RawE0 → RawE0 → Bool
  | _, .zero => false
  | .zero, .cons _ _ => true
  | .cons e1 r1, .cons e2 r2 =>
    if e1 == e2 then ltb r1 r2 else ltb e1 e2

def leb (a b : RawE0) : Bool := !ltb b a

theorem ltb_irrefl : (a : RawE0) → ltb a a = false
  | .zero => rfl
  | .cons _ r => by simp [ltb, ltb_irrefl r]

theorem ltb_asym : (a b : RawE0) → ltb a b = true → ltb b a = false
  | .zero, .zero, h => nomatch h
  | .zero, .cons _ _, _ => rfl
  | .cons _ _, .zero, h => nomatch h
  | .cons e1 r1, .cons e2 r2, h => by
    simp only [ltb] at h ⊢
    by_cases he : e1 = e2
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
      exact ltb_asym r1 r2 h
    · have hne1 : (e1 == e2) = false := beq_false_of_ne he
      have hne2 : (e2 == e1) = false := beq_false_of_ne (Ne.symm he)
      rw [hne1] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [hne2]
      simp [ltb_asym e1 e2 h]

theorem ltb_total : (a b : RawE0) → ltb a b = false → ltb b a = false → a = b
  | .zero, .zero, _, _ => rfl
  | .zero, .cons _ _, h, _ => nomatch h
  | .cons _ _, .zero, _, h => nomatch h
  | .cons e1 r1, .cons e2 r2, h1, h2 => by
    simp only [ltb] at h1 h2
    by_cases he : e1 = e2
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte] at h1 h2
      rw [ltb_total r1 r2 h1 h2]
    · have hne1 : (e1 == e2) = false := beq_false_of_ne he
      have hne2 : (e2 == e1) = false := beq_false_of_ne (Ne.symm he)
      rw [hne1] at h1; rw [hne2] at h2
      simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact absurd (ltb_total e1 e2 h1 h2) he

theorem ltb_trans (a b c : RawE0) (h1 : ltb a b = true) (h2 : ltb b c = true) : ltb a c = true := by
  cases a with
  | zero =>
    cases c with
    | zero => cases b <;> cases h2
    | cons _ _ => rfl
  | cons e1 r1 =>
    cases b with
    | zero => cases h1
    | cons e2 r2 =>
      cases c with
      | zero => cases h2
      | cons e3 r3 =>
        simp only [ltb] at h1 h2 ⊢
        by_cases h12 : e1 = e2
        · subst h12
          simp only [beq_self_eq_true, ↓reduceIte] at h1
          by_cases h23 : e1 = e3
          · subst h23
            simp only [beq_self_eq_true, ↓reduceIte] at h2 ⊢
            exact ltb_trans r1 r2 r3 h1 h2
          · have hne : (e1 == e3) = false := beq_false_of_ne h23
            rw [hne] at h2 ⊢
            exact h2
        · have hne12 : (e1 == e2) = false := beq_false_of_ne h12
          rw [hne12] at h1
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          by_cases h23 : e2 = e3
          · subst h23
            have hne13 : (e1 == e2) = false := beq_false_of_ne h12
            rw [hne13]
            exact h1
          · have hne23 : (e2 == e3) = false := beq_false_of_ne h23
            rw [hne23] at h2
            simp only [Bool.false_eq_true, ↓reduceIte] at h2
            have hlt13 := ltb_trans e1 e2 e3 h1 h2
            have h13 : e1 ≠ e3 := by
              intro heq; subst heq; rw [ltb_irrefl] at hlt13; exact nomatch hlt13
            rw [beq_false_of_ne h13]
            exact hlt13

def isCNF : RawE0 → Bool
  | .zero => true
  | .cons e .zero => isCNF e
  | .cons e1 (.cons e2 r) => !ltb e1 e2 && isCNF e1 && isCNF (.cons e2 r)

/-- All top-level exponents of `x` satisfy `ltb exp bound`. -/
def allExpBelow (bound : RawE0) : RawE0 → Bool
  | .zero => true
  | .cons e r => ltb e bound && allExpBelow bound r

theorem cnf_tail_exp_le : (e : RawE0) → (r : RawE0) →
    isCNF (.cons e r) = true →
    ∀ b : RawE0, ltb e b = true → allExpBelow b r = true
  | _, .zero, _, _, _ => rfl
  | e1, .cons e2 r, hcnf, b, heb => by
    simp only [isCNF, Bool.and_eq_true, Bool.not_eq_true'] at hcnf
    rcases hcnf with ⟨⟨hle, _⟩, hr⟩
    have he2b : ltb e2 b = true := by
      by_cases heq : e2 = e1
      · subst heq; exact heb
      · have h21 : ltb e2 e1 = true := by
          cases h : ltb e2 e1 with
          | true => rfl
          | false => exact absurd (ltb_total e1 e2 hle h) (Ne.symm heq)
        exact ltb_trans e2 e1 b h21 heb
    simp only [allExpBelow, Bool.and_eq_true]
    exact ⟨he2b, cnf_tail_exp_le e2 r hr b he2b⟩

end RawE0

/-- Cantor Normal Form ordinals `< ε₀`. -/
abbrev E0 := { x : RawE0 // x.isCNF = true }

namespace E0

instance : DecidableEq E0 := Subtype.instDecidableEq
instance : Repr E0 where reprPrec a n := reprPrec a.val n

def lt (a b : E0) : Prop := RawE0.ltb a.val b.val = true
def le (a b : E0) : Prop := RawE0.ltb b.val a.val = false

instance : LT E0 := ⟨lt⟩
instance : LE E0 := ⟨le⟩

instance (a b : E0) : Decidable (a < b) :=
  inferInstanceAs (Decidable (RawE0.ltb a.val b.val = true))

instance (a b : E0) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (RawE0.ltb b.val a.val = false))

def zero : E0 := ⟨.zero, rfl⟩
instance : OfNat E0 0 := ⟨zero⟩

theorem lt_irrefl (a : E0) : ¬ (a < a) := by
  change ¬ (RawE0.ltb a.val a.val = true)
  rw [RawE0.ltb_irrefl]; decide

theorem lt_trans {a b c : E0} (h1 : a < b) (h2 : b < c) : a < c :=
  RawE0.ltb_trans a.val b.val c.val h1 h2

theorem lt_asymm {a b : E0} (h : a < b) : ¬ (b < a) := by
  change ¬ (RawE0.ltb b.val a.val = true)
  rw [RawE0.ltb_asym a.val b.val h]; decide

theorem le_iff_lt_or_eq {a b : E0} : a ≤ b ↔ a < b ∨ a = b := by
  change RawE0.ltb b.val a.val = false ↔ RawE0.ltb a.val b.val = true ∨ a = b
  constructor
  · intro h
    cases hab : RawE0.ltb a.val b.val with
    | true => exact .inl rfl
    | false => exact .inr (Subtype.ext (RawE0.ltb_total a.val b.val hab h))
  · rintro (hab | rfl)
    · exact RawE0.ltb_asym a.val b.val hab
    · exact RawE0.ltb_irrefl a.val

theorem lt_trichotomy (a b : E0) : a < b ∨ a = b ∨ b < a := by
  cases hab : RawE0.ltb a.val b.val with
  | true => exact .inl hab
  | false =>
    cases hba : RawE0.ltb b.val a.val with
    | true => exact .inr (.inr hba)
    | false => exact .inr (.inl (Subtype.ext (RawE0.ltb_total a.val b.val hab hba)))

theorem zero_le (a : E0) : (0 : E0) ≤ a := by
  change RawE0.ltb a.val .zero = false
  cases a.val <;> rfl

theorem not_lt_zero (a : E0) : ¬ (a < (0 : E0)) := by
  change ¬ (RawE0.ltb a.val .zero = true)
  cases a.val <;> intro h <;> cases h

theorem pos_of_ne_zero {a : E0} (h : a ≠ 0) : (0 : E0) < a := by
  rcases lt_trichotomy 0 a with hlt | heq | hgt
  · exact hlt
  · exact absurd heq.symm h
  · exact absurd hgt (not_lt_zero a)

/-! ### Well-foundedness of `E0.lt` (Gentzen's accessibility jump) -/

theorem isCNF_tail {e r : RawE0} (h : RawE0.isCNF (.cons e r) = true) :
    RawE0.isCNF e = true ∧ RawE0.isCNF r = true := by
  cases r with
  | zero => exact ⟨h, rfl⟩
  | cons e2 r2 =>
    simp only [RawE0.isCNF, Bool.and_eq_true] at h
    exact ⟨h.1.2, h.2⟩

private theorem acc_zero : Acc lt (0 : E0) :=
  Acc.intro 0 (fun y hy => absurd hy (not_lt_zero y))

private theorem acc_cons_aux (e : E0) (he : Acc lt e) :
    ∀ (r : E0), Acc lt r → ∀ (hcnf : RawE0.isCNF (.cons e.val r.val) = true),
      Acc lt ⟨.cons e.val r.val, hcnf⟩ := by
  refine Acc.rec (motive := fun e _ =>
    ∀ (r : E0), Acc lt r → ∀ (hcnf : RawE0.isCNF (.cons e.val r.val) = true),
      Acc lt ⟨.cons e.val r.val, hcnf⟩) ?_ he
  intro e _ ihe r hr
  refine Acc.rec (motive := fun r _ =>
    ∀ (hcnf : RawE0.isCNF (.cons e.val r.val) = true),
      Acc lt ⟨.cons e.val r.val, hcnf⟩) ?_ hr
  intro r _ ihr hcnf
  apply Acc.intro
  intro y hy
  rcases y with ⟨yv, hycnf⟩
  cases yv with
  | zero => exact acc_zero
  | cons ey ry =>
    have ⟨hey, hry⟩ := isCNF_tail hycnf
    change RawE0.ltb (.cons ey ry) (.cons e.val r.val) = true at hy
    simp only [RawE0.ltb] at hy
    by_cases heq : ey = e.val
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hy
      exact ihr ⟨ry, hry⟩ hy hycnf
    · have hne : (ey == e.val) = false := beq_false_of_ne heq
      rw [hne] at hy
      simp only [Bool.false_eq_true, ↓reduceIte] at hy
      have hbelow : RawE0.allExpBelow e.val ry = true :=
        RawE0.cnf_tail_exp_le ey ry hycnf e.val hy
      have acc_all_below : ∀ (w : RawE0) (hw : RawE0.isCNF w = true),
          RawE0.allExpBelow e.val w = true → Acc lt ⟨w, hw⟩ := by
        intro w
        induction w with
        | zero => intro _ _; exact acc_zero
        | cons ew r_w _ ihrw =>
          intro hw hbw
          have ⟨hew, hrw⟩ := isCNF_tail hw
          simp only [RawE0.allExpBelow, Bool.and_eq_true] at hbw
          exact ihe ⟨ew, hew⟩ hbw.1 ⟨r_w, hrw⟩ (ihrw hrw hbw.2) hw
      exact ihe ⟨ey, hey⟩ hy ⟨ry, hry⟩ (acc_all_below ry hry hbelow) hycnf

theorem acc_raw : (x : RawE0) → (hx : RawE0.isCNF x = true) → Acc lt ⟨x, hx⟩
  | .zero, _ => acc_zero
  | .cons e r, hx =>
    let ⟨he, hr⟩ := isCNF_tail hx
    acc_cons_aux ⟨e, he⟩ (acc_raw e he) ⟨r, hr⟩ (acc_raw r hr) hx

theorem wf_lt : WellFounded lt :=
  ⟨fun a => acc_raw a.val a.property⟩

instance : WellFoundedRelation E0 where
  rel := lt
  wf  := wf_lt

/-! ### Constructors & Ordinal Operations (`ω^α`, `+`, `⊕`, `ofNat`, `τ`, `norm`) -/

def omegaPow (e : E0) : E0 := ⟨.cons e.val .zero, e.property⟩

def one : E0 := omegaPow 0
instance : OfNat E0 1 := ⟨one⟩

/-- Standard left-absorbing ordinal addition `a + b` on CNFs. -/
def rawAdd : RawE0 → RawE0 → RawE0
  | .zero, b => b
  | a, .zero => a
  | .cons e1 r1, .cons e2 r2 =>
    if RawE0.ltb e1 e2 then .cons e2 r2
    else .cons e1 (rawAdd r1 (.cons e2 r2))

theorem rawAdd_isCNF : (a b : RawE0) → RawE0.isCNF a = true → RawE0.isCNF b = true →
    RawE0.isCNF (rawAdd a b) = true
  | .zero, b, _, hb => by simpa [rawAdd] using hb
  | .cons e1 r1, .zero, ha, _ => by simpa [rawAdd] using ha
  | .cons e1 r1, .cons e2 r2, ha, hb => by
    simp only [rawAdd]
    cases hlt : RawE0.ltb e1 e2 with
    | true => simp [hb]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ⟨he1, hr1⟩ := isCNF_tail ha
      have ih := rawAdd_isCNF r1 (.cons e2 r2) hr1 hb
      cases hres : rawAdd r1 (.cons e2 r2) with
      | zero =>
        cases r1 with
        | zero => simp [rawAdd] at hres
        | cons er rr =>
          simp only [rawAdd] at hres
          split at hres <;> contradiction
      | cons eh rh =>
        rw [hres] at ih
        simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨⟨?_, he1⟩, ih⟩
        cases r1 with
        | zero =>
          simp [rawAdd] at hres
          rcases hres with ⟨rfl, _⟩
          exact hlt
        | cons er rr =>
          simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at ha
          have her : RawE0.ltb e1 er = false := ha.1.1
          dsimp only [rawAdd] at hres
          by_cases hlt2 : RawE0.ltb er e2 = true
          · rw [ite_eq_left hlt2] at hres
            injection hres with h1 _
            subst h1
            exact hlt
          · rw [ite_eq_right hlt2] at hres
            injection hres with h1 _
            subst h1
            exact her

def add (a b : E0) : E0 := ⟨rawAdd a.val b.val, rawAdd_isCNF a.val b.val a.property b.property⟩
instance : Add E0 := ⟨add⟩

def ofNat : Nat → E0
  | 0     => 0
  | n + 1 => ofNat n + 1

def omega : E0 := omegaPow 1

/-- Tower `τ_0 = 0`, `τ_{s + 1} = ω^(τ_s)`. -/
def tau : Nat → E0
  | 0     => 0
  | s + 1 => omegaPow (tau s)

/-- Natural (Hessenberg) sum `a ⊕ b` merging CNF exponents in non-increasing order. -/
def rawNatAdd : RawE0 → RawE0 → RawE0
  | .zero, b => b
  | a, .zero => a
  | .cons e1 r1, .cons e2 r2 =>
    if RawE0.ltb e1 e2 then .cons e2 (rawNatAdd (.cons e1 r1) r2)
    else .cons e1 (rawNatAdd r1 (.cons e2 r2))
termination_by a b => sizeOf a + sizeOf b

theorem rawNatAdd_head : (a b eh rh : RawE0) →
    rawNatAdd a b = .cons eh rh →
    (∃ ra, a = .cons eh ra) ∨ (∃ rb, b = .cons eh rb)
  | .zero, b, eh, rh, h => by simp [rawNatAdd] at h; exact .inr ⟨rh, h⟩
  | .cons e1 r1, .zero, eh, rh, h => by simp [rawNatAdd] at h; exact .inl ⟨rh, by rw [h.1, h.2]⟩
  | .cons e1 r1, .cons e2 r2, eh, rh, h => by
    simp only [rawNatAdd] at h
    split at h
    · injection h with h1 _; exact .inr ⟨r2, by rw [h1]⟩
    · injection h with h1 _; exact .inl ⟨r1, by rw [h1]⟩

theorem rawNatAdd_isCNF : (a b : RawE0) → RawE0.isCNF a = true → RawE0.isCNF b = true →
    RawE0.isCNF (rawNatAdd a b) = true
  | .zero, b, _, hb => by simpa [rawNatAdd] using hb
  | .cons e1 r1, .zero, ha, _ => by simpa [rawNatAdd] using ha
  | .cons e1 r1, .cons e2 r2, ha, hb => by
    simp only [rawNatAdd]
    have ⟨he1, hr1⟩ := isCNF_tail ha
    have ⟨he2, hr2⟩ := isCNF_tail hb
    cases hlt : RawE0.ltb e1 e2 with
    | true =>
      simp only [↓reduceIte]
      have ih := rawNatAdd_isCNF (.cons e1 r1) r2 ha hr2
      cases hres : rawNatAdd (.cons e1 r1) r2 with
      | zero => exact he2
      | cons eh rh =>
        rw [hres] at ih
        simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨⟨?_, he2⟩, ih⟩
        rcases rawNatAdd_head (.cons e1 r1) r2 eh rh hres with ⟨ra, hra⟩ | ⟨rb, hrb⟩
        · injection hra with h1 _; subst h1
          exact RawE0.ltb_asym e1 e2 hlt
        · subst hrb
          simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at hb
          exact hb.1.1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have ih := rawNatAdd_isCNF r1 (.cons e2 r2) hr1 hb
      cases hres : rawNatAdd r1 (.cons e2 r2) with
      | zero => exact he1
      | cons eh rh =>
        rw [hres] at ih
        simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨⟨?_, he1⟩, ih⟩
        rcases rawNatAdd_head r1 (.cons e2 r2) eh rh hres with ⟨ra, hra⟩ | ⟨rb, hrb⟩
        · subst hra
          simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at ha
          exact ha.1.1
        · injection hrb with h1 _; subst h1
          exact hlt
termination_by a b => sizeOf a + sizeOf b

def oplus (a b : E0) : E0 :=
  ⟨rawNatAdd a.val b.val, rawNatAdd_isCNF a.val b.val a.property b.property⟩

infixl:65 " ⊕ " => oplus

/-! ### Successor / Limit Classification & Buchholz–Wainer Fundamental Sequences -/

def isSuccRaw : RawE0 → Bool
  | .zero => false
  | .cons .zero .zero => true
  | .cons _ r => isSuccRaw r

def isSucc (a : E0) : Bool := isSuccRaw a.val
def isLimit (a : E0) : Bool := (a.val != .zero) && !isSuccRaw a.val

/-- Repeat `ω^e` `k` times before `.zero`. -/
def repeatOmega (e : RawE0) : Nat → RawE0
  | 0     => .zero
  | k + 1 => .cons e (repeatOmega e k)

theorem repeatOmega_isCNF (e : RawE0) (he : RawE0.isCNF e = true) :
    (k : Nat) → RawE0.isCNF (repeatOmega e k) = true
  | 0 => rfl
  | k + 1 => by
    have ih := repeatOmega_isCNF e he k
    cases k with
    | zero => exact he
    | succ k' =>
      change (!RawE0.ltb e e && RawE0.isCNF e && RawE0.isCNF (.cons e (repeatOmega e k'))) = true
      rw [RawE0.ltb_irrefl, he]
      exact ih

/-- Predecessor of a successor CNF ordinal (`none` if `0` or limit). -/
def predSuccRaw : RawE0 → Option RawE0
  | .zero => none
  | .cons e r =>
    match r with
    | .zero =>
      match e with
      | .zero => some .zero
      | .cons _ _ => none
    | .cons e2 r2 =>
      match predSuccRaw (.cons e2 r2) with
      | some r' => some (.cons e r')
      | none    => none

/-- Buchholz–Wainer fundamental sequence on raw CNFs. -/
def rawFund (n : Nat) : RawE0 → RawE0
  | .zero => .zero
  | .cons e r =>
    match r with
    | .zero =>
      match e with
      | .zero => .zero
      | .cons ee er =>
        match predSuccRaw (.cons ee er) with
        | some γ => repeatOmega γ (n + 1)
        | none   => .cons (rawFund n (.cons ee er)) .zero
    | .cons e2 r2 => .cons e (rawFund n (.cons e2 r2))

private theorem predSuccRaw_lt : (x y : RawE0) →
    RawE0.isCNF x = true → predSuccRaw x = some y →
    RawE0.isCNF y = true ∧ RawE0.ltb y x = true ∧
    (∀ eh rh, y = .cons eh rh → ∃ rx, x = .cons eh rx)
  | .zero, _, _, h => nomatch h
  | .cons .zero .zero, y, _, h => by
    simp [predSuccRaw] at h; subst h
    exact ⟨rfl, rfl, fun _ _ h => nomatch h⟩
  | .cons (.cons _ _) .zero, _, _, h => nomatch h
  | .cons e (.cons e2 r2), y, hx, h => by
    have ⟨he, hr⟩ := isCNF_tail hx
    simp only [predSuccRaw] at h
    cases hp : predSuccRaw (.cons e2 r2) with
    | none => rw [hp] at h; exact nomatch h
    | some r' =>
      rw [hp] at h; injection h with hy; subst hy
      obtain ⟨hr'cnf, hr'lt, hr'hd⟩ := predSuccRaw_lt (.cons e2 r2) r' hr hp
      refine ⟨?_, ?_, fun eh rh heq => ?_⟩
      · cases r' with
        | zero => exact he
        | cons eh rh =>
          obtain ⟨rx, hrx⟩ := hr'hd eh rh rfl
          injection hrx with h1 _; subst h1
          simp only [RawE0.isCNF, Bool.and_eq_true] at hx ⊢
          exact ⟨hx.1, hr'cnf⟩
      · simp [RawE0.ltb, hr'lt]
      · injection heq with h1 _; subst h1; exact ⟨.cons e2 r2, rfl⟩

theorem rawFund_props (n : Nat) : (x : RawE0) → RawE0.isCNF x = true → x ≠ .zero →
    RawE0.isCNF (rawFund n x) = true ∧ RawE0.ltb (rawFund n x) x = true
  | .zero, _, hne => absurd rfl hne
  | .cons .zero .zero, _, _ => ⟨rfl, rfl⟩
  | .cons (.cons ee er) .zero, hx, _ => by
    have he : RawE0.isCNF (.cons ee er) = true := hx
    simp only [rawFund]
    cases hp : predSuccRaw (.cons ee er) with
    | some γ =>
      obtain ⟨hγcnf, hγlt, _⟩ := predSuccRaw_lt (.cons ee er) γ he hp
      refine ⟨repeatOmega_isCNF γ hγcnf (n + 1), ?_⟩
      change RawE0.ltb (.cons γ (repeatOmega γ n)) (.cons (.cons ee er) .zero) = true
      simp only [RawE0.ltb]
      have hneγ : γ ≠ .cons ee er := by
        intro h; subst h; rw [RawE0.ltb_irrefl] at hγlt; exact nomatch hγlt
      rw [beq_false_of_ne hneγ]; exact hγlt
    | none =>
      obtain ⟨hfcnf, hflt⟩ := rawFund_props n (.cons ee er) he (fun h => nomatch h)
      refine ⟨hfcnf, ?_⟩
      simp only [RawE0.ltb]
      have hnef : rawFund n (.cons ee er) ≠ .cons ee er := by
        intro h; rw [h, RawE0.ltb_irrefl] at hflt; exact nomatch hflt
      rw [beq_false_of_ne hnef]; exact hflt
  | .cons e (.cons e2 r2), hx, _ => by
    have ⟨he, hr⟩ := isCNF_tail hx
    obtain ⟨hfcnf, hflt⟩ := rawFund_props n (.cons e2 r2) hr (fun h => nomatch h)
    simp only [rawFund]
    refine ⟨?_, ?_⟩
    · cases hf : rawFund n (.cons e2 r2) with
      | zero => exact he
      | cons eh rh =>
        rw [hf] at hfcnf hflt
        simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at hx ⊢
        refine ⟨⟨?_, he⟩, hfcnf⟩
        have hle_e2_e : RawE0.ltb e e2 = false := hx.1.1
        simp only [RawE0.ltb] at hflt
        by_cases heq : eh = e2
        · subst heq; exact hle_e2_e
        · rw [beq_false_of_ne heq] at hflt
          simp only [Bool.false_eq_true, ↓reduceIte] at hflt
          cases hbad : RawE0.ltb e eh with
          | false => rfl
          | true =>
            have h12 := RawE0.ltb_trans e eh e2 hbad hflt
            rw [hle_e2_e] at h12; exact nomatch h12
    · simp [RawE0.ltb, hflt]

def fund (a : E0) (n : Nat) : E0 :=
  if h : a = 0 then 0
  else ⟨rawFund n a.val, (rawFund_props n a.val a.property (fun hv => h (Subtype.ext hv))).1⟩

theorem fund_lt {a : E0} (ha : a ≠ 0) (n : Nat) : fund a n < a := by
  change RawE0.ltb (fund a n).val a.val = true
  simp only [fund, dite_eq_right ha]
  exact (rawFund_props n a.val a.property (fun hv => ha (Subtype.ext hv))).2

@[simp] theorem fund_zero (n : Nat) : fund 0 n = 0 := rfl

/-! ### Hardy Hierarchy `H` and Fast-Growing Hierarchy `F` -/

def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0,     x => x
  | k + 1, x => f (iterNat f k x)

def H (a : E0) (x : Nat) : Nat :=
  if h : a = 0 then x
  else if a.isSucc then H (fund a 0) (x + 1)
  else H (fund a x) x
termination_by a
decreasing_by
  · exact fund_lt h 0
  · exact fund_lt h x

def F (a : E0) (x : Nat) : Nat :=
  if h : a = 0 then x + 1
  else if a.isSucc then
    let pred := fund a 0
    have _ : pred < a := fund_lt h 0
    iterNat (F pred) (x + 1) x
  else F (fund a x) x
termination_by a
decreasing_by
  · assumption
  · exact fund_lt h x

/-! ### Coefficient Norm `N(α)` (Caicedo Def. 2.3 / Kapila F5) -/

def countRun (target : RawE0) : RawE0 → Nat × RawE0
  | .zero => (0, .zero)
  | .cons e' r' =>
    if e' == target then
      let (k, tail) := countRun target r'
      (k + 1, tail)
    else (0, .cons e' r')

theorem countRun_size (target : RawE0) : (w : RawE0) → sizeOf (countRun target w).2 ≤ sizeOf w
  | .zero => Nat.le_refl _
  | .cons e' r' => by
    simp only [countRun]
    by_cases h : (e' == target) = true
    · simp only [h, ↓reduceIte]
      have ih := countRun_size target r'
      simp_wf
      omega
    · simp [h]

def rawNorm : RawE0 → Nat
  | .zero => 0
  | .cons e r =>
    let res := countRun e r
    Nat.max (Nat.max (res.1 + 1) (rawNorm e)) (rawNorm res.2)
termination_by x => sizeOf x
decreasing_by
  all_goals simp_wf
  · omega
  · exact Nat.lt_of_le_of_lt (countRun_size e r) (by simp_wf; omega)

def norm (a : E0) : Nat := rawNorm a.val

#print axioms wf_lt
#print axioms fund_lt
#print axioms H
#print axioms F
end E0
end BeeperPA.Ordinal
