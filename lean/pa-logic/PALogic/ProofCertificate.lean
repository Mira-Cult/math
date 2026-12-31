import PALogic.Hilbert

/-! Executable finite certificates for the existing classical Hilbert PA
calculus. Raw rule parameters and subtrees carry no proof hypotheses;
the checker validates every rule, including substitution side conditions.
The logical acceptance relation is independent of Boolean evaluation. -/
set_option autoImplicit false
namespace PALogic.Spec.PA

inductive Certificate where
  | mp (p q : Form) (major minor : Certificate)
  | gen (x : Nat) (p : Form) (child : Certificate)
  | k1 (p q : Form)
  | k2 (p q r : Form)
  | k3 (p q : Form)
  | allDist (x : Nat) (p q : Form)
  | allVacuous (x : Nat) (p : Form)
  | allElim (x : Nat) (t : Term) (p : Form)
  | eqRefl (t : Term)
  | eqSubst (x : Nat) (t u : Term) (p : Form)
  | pa1 (t : Term)
  | pa2 (t u : Term)
  | pa3 (t : Term)
  | pa4 (t u : Term)
  | pa5 (t : Term)
  | pa6 (t u : Term)
  | ltZero (t : Term)
  | ltSucc (t u : Term)
  | ind (x : Nat) (p : Form)
  deriving Repr

namespace Certificate

def safeCheck (x : Nat) (t : Term) : Form → Bool
  | .eq _ _ | .lt _ _ => true
  | .imp p q => safeCheck x t p && safeCheck x t q
  | .neg p => safeCheck x t p
  | .all y p => decide (y = x) || (decide (y ∉ t.vars) && safeCheck x t p)

@[simp] theorem safeCheck_exact (x : Nat) (t : Term) (p : Form) :
    safeCheck x t p = true ↔ SafeSubst x t p := by
  induction p <;> simp_all [safeCheck, SafeSubst]

def conclusion : Certificate → Form
  | .mp _p q _major _minor => q
  | .gen x p _child => .all x p
  | .k1 p q => .imp p (.imp q p)
  | .k2 p q r => .imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r))
  | .k3 p q => .imp (.imp (.neg q) (.neg p)) (.imp p q)
  | .allDist x p q => .imp (.all x (.imp p q)) (.imp (.all x p) (.all x q))
  | .allVacuous x p => .imp p (.all x p)
  | .allElim x t p => .imp (.all x p) (p.subst x t)
  | .eqRefl t => .eq t t
  | .eqSubst x t u p => .imp (.eq t u) (.imp (p.subst x t) (p.subst x u))
  | .pa1 t => .neg (.eq (.succ t) .zero)
  | .pa2 t u => .imp (.eq (.succ t) (.succ u)) (.eq t u)
  | .pa3 t => .eq (.add t .zero) t
  | .pa4 t u => .eq (.add t (.succ u)) (.succ (.add t u))
  | .pa5 t => .eq (.mul t .zero) .zero
  | .pa6 t u => .eq (.mul t (.succ u)) (.add (.mul t u) t)
  | .ltZero t => .neg (.lt t .zero)
  | .ltSucc t u => .iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u))
  | .ind x p => inductionAx x p

def Valid : Certificate → Prop
  | .mp p q major minor => Valid major ∧ Valid minor ∧ conclusion major = .imp p q ∧ conclusion minor = p
  | .gen _x p child => Valid child ∧ conclusion child = p
  | .k1 _p _q => True
  | .k2 _p _q _r => True
  | .k3 _p _q => True
  | .allDist _x _p _q => True
  | .allVacuous x p => x ∉ p.freeVars
  | .allElim x t p => SafeSubst x t p
  | .eqRefl _t => True
  | .eqSubst x t u p => SafeSubst x t p ∧ SafeSubst x u p
  | .pa1 _t => True
  | .pa2 _t _u => True
  | .pa3 _t => True
  | .pa4 _t _u => True
  | .pa5 _t => True
  | .pa6 _t _u => True
  | .ltZero _t => True
  | .ltSucc _t _u => True
  | .ind x p => SafeSubst x .zero p ∧ SafeSubst x (.succ (.var x)) p

def validb : Certificate → Bool
  | .mp p q major minor => validb major && validb minor && decide (conclusion major = .imp p q) && decide (conclusion minor = p)
  | .gen _x p child => validb child && decide (conclusion child = p)
  | .k1 _p _q => true
  | .k2 _p _q _r => true
  | .k3 _p _q => true
  | .allDist _x _p _q => true
  | .allVacuous x p => decide (x ∉ p.freeVars)
  | .allElim x t p => safeCheck x t p
  | .eqRefl _t => true
  | .eqSubst x t u p => safeCheck x t p && safeCheck x u p
  | .pa1 _t => true
  | .pa2 _t _u => true
  | .pa3 _t => true
  | .pa4 _t _u => true
  | .pa5 _t => true
  | .pa6 _t _u => true
  | .ltZero _t => true
  | .ltSucc _t _u => true
  | .ind x p => safeCheck x .zero p && safeCheck x (.succ (.var x)) p


@[simp] theorem validb_exact (c : Certificate) : validb c = true ↔ Valid c := by
  induction c <;> simp_all [validb, Valid, and_assoc]

theorem sound (c : Certificate) : Valid c → Derives (conclusion c) := by
  induction c with
  | mp p q major minor ih1 ih2 =>
      intro h
      rcases h with ⟨h1,h2,e1,e2⟩
      have a := ih1 h1
      have b := ih2 h2
      rw [e1] at a
      rw [e2] at b
      exact Derives.mp a b
  | gen x p child ih =>
      intro h
      have a := ih h.1
      rw [h.2] at a
      exact Derives.gen x a
  | k1 p q => intro _; exact Derives.k1 p q
  | k2 p q r => intro _; exact Derives.k2 p q r
  | k3 p q => intro _; exact Derives.k3 p q
  | allDist x p q => intro _; exact Derives.allDist x p q
  | allVacuous x p => intro h; exact Derives.allVacuous x p h
  | allElim x t p => intro h; exact Derives.allElim x t p h
  | eqRefl t => intro _; exact Derives.eqRefl t
  | eqSubst x t u p => intro h; exact Derives.eqSubst x t u p h.1 h.2
  | pa1 t => intro _; exact Derives.pa1 t
  | pa2 t u => intro _; exact Derives.pa2 t u
  | pa3 t => intro _; exact Derives.pa3 t
  | pa4 t u => intro _; exact Derives.pa4 t u
  | pa5 t => intro _; exact Derives.pa5 t
  | pa6 t u => intro _; exact Derives.pa6 t u
  | ltZero t => intro _; exact Derives.ltZero t
  | ltSucc t u => intro _; exact Derives.ltSucc t u
  | ind x p => intro h; exact Derives.ind x p h.1 h.2

theorem complete {p : Form} (h : Derives p) : ∃ c : Certificate, Valid c ∧ conclusion c = p := by
  induction h with
  | @mp p q _ _ ih1 ih2 =>
      obtain ⟨major,h1,e1⟩ := ih1
      obtain ⟨minor,h2,e2⟩ := ih2
      exact ⟨.mp p q major minor, ⟨h1,h2,e1,e2⟩,rfl⟩
  | @gen x p _ ih =>
      obtain ⟨child,h,e⟩ := ih
      exact ⟨.gen x p child, ⟨h,e⟩,rfl⟩
  | k1 p q => exact ⟨.k1 p q, True.intro, rfl⟩
  | k2 p q r => exact ⟨.k2 p q r, True.intro, rfl⟩
  | k3 p q => exact ⟨.k3 p q, True.intro, rfl⟩
  | allDist x p q => exact ⟨.allDist x p q, True.intro, rfl⟩
  | allVacuous x p hx => exact ⟨.allVacuous x p, hx, rfl⟩
  | allElim x t p h => exact ⟨.allElim x t p, h, rfl⟩
  | eqRefl t => exact ⟨.eqRefl t, True.intro, rfl⟩
  | eqSubst x t u p ht hu => exact ⟨.eqSubst x t u p, ⟨ht,hu⟩, rfl⟩
  | pa1 t => exact ⟨.pa1 t, True.intro, rfl⟩
  | pa2 t u => exact ⟨.pa2 t u, True.intro, rfl⟩
  | pa3 t => exact ⟨.pa3 t, True.intro, rfl⟩
  | pa4 t u => exact ⟨.pa4 t u, True.intro, rfl⟩
  | pa5 t => exact ⟨.pa5 t, True.intro, rfl⟩
  | pa6 t u => exact ⟨.pa6 t u, True.intro, rfl⟩
  | ltZero t => exact ⟨.ltZero t, True.intro, rfl⟩
  | ltSucc t u => exact ⟨.ltSucc t u, True.intro, rfl⟩
  | ind x p h0 hs => exact ⟨.ind x p, ⟨h0,hs⟩, rfl⟩

def Accepts (c : Certificate) (p : Form) : Prop := Valid c ∧ conclusion c = p

def check (c : Certificate) (p : Form) : Bool :=
  validb c && decide (conclusion c = p)

@[simp] theorem check_exact (c : Certificate) (p : Form) :
    check c p = true ↔ Accepts c p := by
  simp [check, Accepts]

theorem accepts_sound {c : Certificate} {p : Form} (h : Accepts c p) : Derives p :=
  h.2 ▸ sound c h.1

theorem derives_iff_certified (p : Form) : Derives p ↔ ∃ c, Accepts c p :=
  ⟨complete, fun ⟨_,h⟩ => accepts_sound h⟩

#print axioms check_exact
#print axioms accepts_sound
#print axioms derives_iff_certified
end Certificate
end PALogic.Spec.PA
