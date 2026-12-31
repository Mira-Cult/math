import L2Logic.ACA0Theory

/-! Executable certificates for the genuine arithmetic-comprehension
restriction of the existing L2 Hilbert calculus. Every syntactic guard
is checked. The checker is independent of model truth. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0
open L2Logic.L2 PALogic.Spec.PA

def arithCheck : L2.Form→Bool
  | .eq .. | .lt .. | .mem .. => true
  | .imp p q => arithCheck p && arithCheck q
  | .neg p | .all0 _ p => arithCheck p
  | .all1 .. => false

def safe0 (x : Nat) (t : Term) : L2.Form→Bool
  | .eq .. | .lt .. | .mem .. => true
  | .imp p q => safe0 x t p && safe0 x t q
  | .neg p | .all1 _ p => safe0 x t p
  | .all0 y p => decide (y=x) || (decide (y∉t.vars) && safe0 x t p)

def safe1 (X Y : Nat) : L2.Form→Bool
  | .eq .. | .lt .. | .mem .. => true
  | .imp p q => safe1 X Y p && safe1 X Y q
  | .neg p | .all0 _ p => safe1 X Y p
  | .all1 Z p => decide (Z=X) || (decide (Z≠Y) && safe1 X Y p)

@[simp] theorem arithCheck_exact (p : L2.Form) : arithCheck p=true ↔ IsArith p := by
  induction p <;> simp_all [arithCheck,IsArith]
@[simp] theorem safe0_exact (x : Nat) (t : Term) (p : L2.Form) : safe0 x t p=true ↔ SafeSubst0 x t p := by
  induction p <;> simp_all [safe0,SafeSubst0]
@[simp] theorem safe1_exact (X Y : Nat) (p : L2.Form) : safe1 X Y p=true ↔ SafeSubst1 X Y p := by
  induction p <;> simp_all [safe1,SafeSubst1]

inductive AxCertificate where
  | k1 (p q : L2.Form)
  | k2 (p q r : L2.Form)
  | k3 (p q : L2.Form)
  | all0Dist (x : Nat) (p q : L2.Form)
  | all0Vacuous (x : Nat) (p : L2.Form)
  | all0Elim (x : Nat) (t : Term) (p : L2.Form)
  | all1Dist (X : Nat) (p q : L2.Form)
  | all1Vacuous (X : Nat) (p : L2.Form)
  | all1Elim (X Y : Nat) (p : L2.Form)
  | eqRefl (t : Term)
  | eqSubst (x : Nat) (t u : Term) (p : L2.Form)
  | pa1 (t : Term)
  | pa2 (t u : Term)
  | pa3 (t : Term)
  | pa4 (t u : Term)
  | pa5 (t : Term)
  | pa6 (t u : Term)
  | ltZero (t : Term)
  | ltSucc (t u : Term)
  | ind (x : Nat) (p : L2.Form)
  | arithComp (x X : Nat) (p : L2.Form)
  deriving DecidableEq, Repr

namespace AxCertificate
def conclusion : AxCertificate→L2.Form
  | .k1 p q => .imp p (.imp q p)
  | .k2 p q r => .imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r))
  | .k3 p q => .imp (.imp (.neg q) (.neg p)) (.imp p q)
  | .all0Dist x p q => .imp (.all0 x (.imp p q)) (.imp (.all0 x p) (.all0 x q))
  | .all0Vacuous x p => .imp p (.all0 x p)
  | .all0Elim x t p => .imp (.all0 x p) (p.subst0 x t)
  | .all1Dist X p q => .imp (.all1 X (.imp p q)) (.imp (.all1 X p) (.all1 X q))
  | .all1Vacuous X p => .imp p (.all1 X p)
  | .all1Elim X Y p => .imp (.all1 X p) (p.subst1 X Y)
  | .eqRefl t => .eq t t
  | .eqSubst x t u p => .imp (.eq t u) (.imp (p.subst0 x t) (p.subst0 x u))
  | .pa1 t => .neg (.eq (.succ t) .zero)
  | .pa2 t u => .imp (.eq (.succ t) (.succ u)) (.eq t u)
  | .pa3 t => .eq (.add t .zero) t
  | .pa4 t u => .eq (.add t (.succ u)) (.succ (.add t u))
  | .pa5 t => .eq (.mul t .zero) .zero
  | .pa6 t u => .eq (.mul t (.succ u)) (.add (.mul t u) t)
  | .ltZero t => .neg (.lt t .zero)
  | .ltSucc t u => .iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u))
  | .ind x p => L2Logic.L2.inductionAx x p
  | .arithComp x X p => CodedOmega.arithCA x X p

def validb : AxCertificate→Bool
  | .all0Vacuous x p => decide (x∉p.freeNumVars)
  | .all0Elim x t p => safe0 x t p
  | .all1Vacuous X p => decide (X∉p.freeSetVars)
  | .all1Elim X Y p => safe1 X Y p
  | .eqSubst x t u p => safe0 x t p && safe0 x u p
  | .ind x p => arithCheck p && safe0 x .zero p && safe0 x (.succ (.var x)) p
  | .arithComp _ X p => arithCheck p && decide (X∉p.freeSetVars)
  | _ => true

/-- Independent structural guard relation. -/
def Valid : AxCertificate→Prop
  | .all0Vacuous x p => x∉p.freeNumVars
  | .all0Elim x t p => SafeSubst0 x t p
  | .all1Vacuous X p => X∉p.freeSetVars
  | .all1Elim X Y p => SafeSubst1 X Y p
  | .eqSubst x t u p => SafeSubst0 x t p ∧ SafeSubst0 x u p
  | .ind x p => (IsArith p ∧ SafeSubst0 x .zero p) ∧ SafeSubst0 x (.succ (.var x)) p
  | .arithComp _ X p => IsArith p ∧ X∉p.freeSetVars
  | _ => True

@[simp] theorem validbExact (a : AxCertificate) : a.validb=true ↔ a.Valid := by
  cases a <;> simp [validb,Valid]

theorem sound (a : AxCertificate) (h : a.validb=true) : Axiom a.conclusion := by
  cases a <;> simp only [validb,Bool.and_eq_true,decide_eq_true_eq,arithCheck_exact,safe0_exact,safe1_exact] at h
  all_goals dsimp only [conclusion]
  · exact Axiom.k1 _ _
  · exact Axiom.k2 _ _ _
  · exact Axiom.k3 _ _
  · exact Axiom.all0Dist _ _ _
  · exact Axiom.all0Vacuous _ _ h
  · exact Axiom.all0Elim _ _ _ h
  · exact Axiom.all1Dist _ _ _
  · exact Axiom.all1Vacuous _ _ h
  · exact Axiom.all1Elim _ _ _ h
  · exact Axiom.eqRefl _
  · exact Axiom.eqSubst _ _ _ _ h.1 h.2
  · exact Axiom.pa1 _
  · exact Axiom.pa2 _ _
  · exact Axiom.pa3 _
  · exact Axiom.pa4 _ _
  · exact Axiom.pa5 _
  · exact Axiom.pa6 _ _
  · exact Axiom.ltZero _
  · exact Axiom.ltSucc _ _
  · exact Axiom.ind _ _ h.1.1 h.1.2 h.2
  · exact Axiom.arithComp _ _ _ h.1 h.2

theorem complete {p : L2.Form} (h : Axiom p) :
    ∃ a : AxCertificate, a.validb=true ∧ a.conclusion=p := by
  cases h with
  | k1 p q => exact ⟨.k1 p q,rfl,rfl⟩
  | k2 p q r => exact ⟨.k2 p q r,rfl,rfl⟩
  | k3 p q => exact ⟨.k3 p q,rfl,rfl⟩
  | all0Dist x p q => exact ⟨.all0Dist x p q,rfl,rfl⟩
  | all0Vacuous x p h => exact ⟨.all0Vacuous x p,by simpa [validb] using h,rfl⟩
  | all0Elim x t p h => exact ⟨.all0Elim x t p,by simpa [validb] using h,rfl⟩
  | all1Dist X p q => exact ⟨.all1Dist X p q,rfl,rfl⟩
  | all1Vacuous X p h => exact ⟨.all1Vacuous X p,by simpa [validb] using h,rfl⟩
  | all1Elim X Y p h => exact ⟨.all1Elim X Y p,by simpa [validb] using h,rfl⟩
  | eqRefl t => exact ⟨.eqRefl t,rfl,rfl⟩
  | eqSubst x t u p ht hu => exact ⟨.eqSubst x t u p,by simp [validb,ht,hu],rfl⟩
  | pa1 t => exact ⟨.pa1 t,rfl,rfl⟩
  | pa2 t u => exact ⟨.pa2 t u,rfl,rfl⟩
  | pa3 t => exact ⟨.pa3 t,rfl,rfl⟩
  | pa4 t u => exact ⟨.pa4 t u,rfl,rfl⟩
  | pa5 t => exact ⟨.pa5 t,rfl,rfl⟩
  | pa6 t u => exact ⟨.pa6 t u,rfl,rfl⟩
  | ltZero t => exact ⟨.ltZero t,rfl,rfl⟩
  | ltSucc t u => exact ⟨.ltSucc t u,rfl,rfl⟩
  | ind x p ha h0 hs => exact ⟨.ind x p,by simp [validb,ha,h0,hs],rfl⟩
  | arithComp x X p ha hf => exact ⟨.arithComp x X p,by simp [validb,ha,hf],rfl⟩
end AxCertificate

inductive Certificate where
  | ax (a : AxCertificate)
  | extra (p : L2.Form)
  | mp (p q : L2.Form) (major minor : Certificate)
  | gen0 (x : Nat) (p : L2.Form) (child : Certificate)
  | gen1 (X : Nat) (p : L2.Form) (child : Certificate)
  deriving DecidableEq, Repr

namespace Certificate
def conclusion : Certificate→L2.Form
  | .ax a => a.conclusion
  | .extra p => p
  | .mp _ q _ _ => q
  | .gen0 x p _ => .all0 x p
  | .gen1 X p _ => .all1 X p

def validb (extra : L2.Form→Bool) : Certificate→Bool
  | .ax a => a.validb
  | .extra p => extra p
  | .mp p q major minor => validb extra major && validb extra minor &&
    decide (major.conclusion=.imp p q) && decide (minor.conclusion=p)
  | .gen0 _ p c | .gen1 _ p c => validb extra c && decide (c.conclusion=p)

/-- Independent source proof-tree admission, not a Boolean test or
ambient derivability. -/
def Valid (T : L2.Form→Prop) : Certificate→Prop
  | .ax a => a.Valid
  | .extra p => T p
  | .mp p q major minor => ((Valid T major ∧ Valid T minor) ∧
    major.conclusion=.imp p q) ∧ minor.conclusion=p
  | .gen0 _ p c | .gen1 _ p c => Valid T c ∧ c.conclusion=p

theorem validbExact {extra : L2.Form→Bool} {T : L2.Form→Prop}
    (exactExtra : ∀ p, extra p=true ↔ T p) (c : Certificate) :
    c.validb extra=true ↔ c.Valid T := by
  induction c <;> simp_all [validb,Valid]

def Accepts (T : L2.Form→Prop) (c : Certificate) (p : L2.Form) : Prop :=
  c.Valid T ∧ c.conclusion=p

def check (extra : L2.Form→Bool) (c : Certificate) (p : L2.Form) : Bool :=
  c.validb extra && decide (c.conclusion=p)

theorem checkExact {extra : L2.Form→Bool} {T : L2.Form→Prop}
    (exactExtra : ∀ p, extra p=true ↔ T p) (c : Certificate) (p : L2.Form) :
    check extra c p=true ↔ Accepts T c p := by
  simp [check,Accepts,validbExact exactExtra]

theorem sound {extra : L2.Form→Bool} {T : L2.Form→Prop} (exactExtra : ∀ p, extra p=true ↔ T p)
    (c : Certificate) (h : c.validb extra=true) : Derives T c.conclusion := by
  induction c with
  | ax a => exact .ax (a.sound h)
  | extra p => exact .extra ((exactExtra p).mp h)
  | mp p q major minor ih jh =>
    simp only [validb,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm,hn⟩,em⟩,en⟩ := h
    have m := ih hm
    have n := jh hn
    rw [em] at m; rw [en] at n
    exact .mp m n
  | gen0 x p c ih =>
    simp only [validb,Bool.and_eq_true,decide_eq_true_eq] at h
    have d := ih h.1
    rw [h.2] at d
    exact .gen0 x d
  | gen1 X p c ih =>
    simp only [validb,Bool.and_eq_true,decide_eq_true_eq] at h
    have d := ih h.1
    rw [h.2] at d
    exact .gen1 X d

theorem complete {extra : L2.Form→Bool} {T : L2.Form→Prop} (exactExtra : ∀ p, extra p=true ↔ T p)
    {p : L2.Form} (d : Derives T p) : ∃ c : Certificate, c.validb extra=true ∧ c.conclusion=p := by
  induction d with
  | ax a =>
    obtain ⟨c,h,e⟩ := AxCertificate.complete a
    exact ⟨.ax c,h,e⟩
  | extra h => exact ⟨.extra _,(exactExtra _).mpr h,rfl⟩
  | @mp p q _ _ ih jh =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := jh
    exact ⟨.mp p q a b,by simp [validb,ha,hb,ea,eb],rfl⟩
  | @gen0 x p _ ih =>
    obtain ⟨a,ha,ea⟩ := ih
    exact ⟨.gen0 x p a,by simp [validb,ha,ea],rfl⟩
  | @gen1 X p _ ih =>
    obtain ⟨a,ha,ea⟩ := ih
    exact ⟨.gen1 X p a,by simp [validb,ha,ea],rfl⟩

theorem acceptsSound {extra : L2.Form→Bool} {T : L2.Form→Prop}
    (exactExtra : ∀ p, extra p=true ↔ T p) {c : Certificate} {p : L2.Form}
    (h : Accepts T c p) : Derives T p := by
  have d := sound exactExtra c ((validbExact exactExtra c).mpr h.1)
  rwa [h.2] at d

theorem acceptsComplete {extra : L2.Form→Bool} {T : L2.Form→Prop}
    (exactExtra : ∀ p, extra p=true ↔ T p) {p : L2.Form} (d : Derives T p) :
    ∃ c, Accepts T c p := by
  obtain ⟨c,h,e⟩ := complete exactExtra d
  exact ⟨c,(validbExact exactExtra c).mp h,e⟩

#print axioms checkExact
#print axioms acceptsSound
#print axioms acceptsComplete
#print axioms sound
#print axioms complete
end Certificate
end L2Logic.ACA0
