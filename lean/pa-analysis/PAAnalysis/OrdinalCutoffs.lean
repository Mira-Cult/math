import PAAnalysis.OrdinalCoding

/-! Literal PR initial segments of the existing epsilon-zero notation.
A bound is compiled by structural pairing, not by expanding its
possibly enormous numerical code into successor instructions. -/
namespace BeeperPA.Ordinal.Coding
open Aperture.Bridge Aperture.Code Aperture.Batch

def codeConstant {k : Nat} : RawE0 → PR k
  | .zero => .zero
  | .cons e r => inc (pair (codeConstant e) (codeConstant r))

theorem codeConstant_eval {k : Nat} (a : RawE0) (v : Fin k→Nat) :
    (codeConstant a).eval v=code a := by
  induction a with
  | zero => rfl
  | cons e r ihe ihr => rw [codeConstant,runInc,runPair,ihe,ihr,code_cons]

def cutValid (bound : RawE0) : PR 1 :=
  chooseZero (one validCode (.proj 0)) .zero
    (two rawLess (.proj 0) (codeConstant bound))

def cutStrict (bound : RawE0) : PR 2 :=
  chooseZero (one (cutValid bound) (.proj 0)) .zero
    (chooseZero (one (cutValid bound) (.proj 1)) .zero (two rawLess (.proj 0) (.proj 1)))

theorem cutValid_exact (bound a : RawE0) :
    unary (cutValid bound) (code a)=if a.isCNF && a.ltb bound then 1 else 0 := by
  unfold unary cutValid
  simp only [runChoose,runOne,runTwo,codeConstant_eval,PR.eval,cons,Fin.cases_zero,valid_exact,rawLess_exact]
  cases h : RawE0.isCNF a <;> cases h' : RawE0.ltb a bound <;> simp_all

theorem cutStrict_exact (bound a b : RawE0) :
    test (cutStrict bound) (code a) (code b)=
      if (a.isCNF && a.ltb bound) && (b.isCNF && b.ltb bound) && a.ltb b then 1 else 0 := by
  unfold test cutStrict
  simp only [runChoose,runOne,runTwo,PR.eval,cons,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 from rfl,
    Fin.cases_succ,cutValid_exact,rawLess_exact]
  cases h : (a.isCNF && a.ltb bound) <;>
    cases h' : (b.isCNF && b.ltb bound) <;> cases h'' : a.ltb b <;> simp_all

theorem numeric_cutValid (bound : RawE0) (n : Nat) :
    unary (cutValid bound) n=if (read n).isCNF && (read n).ltb bound then 1 else 0 := by
  rw [←code_read n,cutValid_exact,read_code]

theorem numeric_cutStrict (bound : RawE0) (x y : Nat) :
    test (cutStrict bound) x y=
      if ((read x).isCNF && (read x).ltb bound) &&
        ((read y).isCNF && (read y).ltb bound) && (read x).ltb (read y) then 1 else 0 := by
  rw [←code_read x,←code_read y,cutStrict_exact,read_code,read_code]

/-- ω_0=1 and ω_(n+1)=ω^(ω_n). In particular, ω_2=ω^ω.
These are literal CNF expressions, not named arbitrary rank constants. -/
def tower : Nat → RawE0
  | 0 => .cons .zero .zero
  | n+1 => .cons (tower n) .zero

theorem tower_cnf (n : Nat) : (tower n).isCNF=true := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem tower_strict (n : Nat) : (tower n).ltb (tower (n+1))=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : tower n≠tower (n+1) := by
      intro e
      rw [←e,RawE0.ltb_irrefl] at ih
      cases ih
    change RawE0.ltb (.cons (tower n) .zero) (.cons (tower (n+1)) .zero)=true
    simp [RawE0.ltb,beq_false_of_ne h,ih]

def finiteExpr : Nat → RawE0
  | 0 => .zero
  | n+1 => .cons .zero (finiteExpr n)


theorem below_one (a : RawE0) : a.ltb (tower 0)=true ↔ a=.zero := by
  cases a with
  | zero => simp [tower,RawE0.ltb]
  | cons e r =>
    cases e with
    | zero => simp [tower,RawE0.ltb]
    | cons e s => simp [tower,RawE0.ltb]

theorem below_omega_head (e r : RawE0) :
    (RawE0.cons e r).ltb (tower 1)=true ↔ e=.zero := by
  change (if e == tower 0 then RawE0.ltb r .zero else RawE0.ltb e (tower 0))=true ↔ _
  by_cases h : e=tower 0
  · subst e
    cases r <;> simp [RawE0.ltb,tower]
  · simp [beq_false_of_ne h,below_one]

theorem finite_tail (r : RawE0) (hr : (RawE0.cons .zero r).isCNF=true) :
    ∃ n, r=finiteExpr n := by
  induction r with
  | zero => exact ⟨0,rfl⟩
  | cons e r ihe ihr =>
    simp only [RawE0.isCNF,Bool.and_eq_true,Bool.not_eq_true'] at hr
    have h : RawE0.ltb .zero e = false := hr.1.1
    cases e with
    | zero =>
      obtain ⟨n,hn⟩ := ihr hr.2
      exact ⟨n+1,by rw [finiteExpr,hn]⟩
    | cons e s => cases h

theorem below_omega_finite (a : RawE0) (ha : a.isCNF=true) :
    a.ltb (tower 1)=true ↔ ∃ n, a=finiteExpr n := by
  constructor
  · intro h
    cases a with
    | zero => exact ⟨0,rfl⟩
    | cons e r =>
      have he := (below_omega_head e r).mp h
      subst e
      obtain ⟨n,hn⟩ := finite_tail r ha
      exact ⟨n+1,by rw [finiteExpr,hn]⟩
  · rintro ⟨n,rfl⟩
    cases n with
    | zero => rfl
    | succ n => exact (below_omega_head _ _).mpr rfl

theorem below_omegaOmega_head (e r : RawE0) :
    (RawE0.cons e r).ltb (tower 2)=true ↔ e.ltb (tower 1)=true := by
  change (if e == tower 1 then RawE0.ltb r .zero else RawE0.ltb e (tower 1))=true ↔ _
  by_cases h : e=tower 1
  · subst e
    cases r <;> simp [RawE0.ltb_irrefl,RawE0.ltb]
  · simp [beq_false_of_ne h]

/-- The actual initial cut at ω^ω is exactly the legal CNF terms whose
top-level exponents are finite. -/
theorem below_omegaOmega (a : RawE0) (ha : a.isCNF=true) :
    a.ltb (tower 2)=true ↔ RawE0.allExpBelow (tower 1) a=true := by
  cases a with
  | zero => rfl
  | cons e r =>
    rw [below_omegaOmega_head]
    simp only [RawE0.allExpBelow,Bool.and_eq_true]
    exact ⟨fun h => ⟨h,RawE0.cnf_tail_exp_le e r ha _ h⟩, And.left⟩

#print axioms codeConstant_eval
#print axioms cutValid_exact
#print axioms cutStrict_exact
#print axioms numeric_cutValid
#print axioms numeric_cutStrict
#print axioms below_omega_finite
#print axioms below_omegaOmega
end BeeperPA.Ordinal.Coding
