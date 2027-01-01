import L2Logic.Pi11CABI.Hilbert
import L2Logic.ACA0Certificate

/-!
# Certificate admission for the full Π¹₁-CA + BI calculus

Search terms · full bar induction | Hilbert certificate | Π¹₁ comprehension |
rule guard | induction on arbitrary formulas | executable checker

Reuse the two-sorted certificate syntax, stored conclusions and numerical
format. The interpretation of the three scheme slots is specific to this
theory. The induction slot drops the arithmetic restriction. In the
comprehension slot the formula must be ∀Y α for arithmetic α. The extra
slot must contain an exact bar-induction instance including all guards.
Each successful node is justified by an original Pi11CABI.Derives constructor.
-/
set_option autoImplicit false
namespace L2Logic.Pi11CABI.Certificates
open L2
open ACA0 (Certificate AxCertificate safe0 arithCheck)

/-- The bar-induction data are recoverable from the antecedent of WF and
the final universal conclusion. We compare the entire formula afterwards. -/
structure Bar where
  prec : Form
  y : Nat
  x : Nat
  X : Nat
  body : Form

namespace Bar

def formula (d : Bar) := biAx d.prec d.y d.x d.X d.body

def parse : Form → Option Bar
  | .imp (.all1 X (.imp (.all0 _ (.imp (.all0 y (.imp prec _)) _)) _))
      (.imp _ (.all0 x body)) => some ⟨prec,y,x,X,body⟩
  | _ => none

def Guard (d : Bar) :=
  IsArith d.prec ∧ d.y ≠ d.x ∧ d.X ∉ d.prec.freeSetVars ∧
    d.y ∉ d.body.freeNumVars ∧ SafeSubst0 d.x (.var d.y) d.body

def guardb (d : Bar) :=
  arithCheck d.prec && (decide (d.y ≠ d.x) && (decide (d.X ∉ d.prec.freeSetVars) &&
    (decide (d.y ∉ d.body.freeNumVars) && safe0 d.x (.var d.y) d.body)))

def check (p : Form) :=
  match parse p with
  | none => false
  | some d => guardb d && decide (formula d = p)

def Instance (p : Form) := ∃ d : Bar, Guard d ∧ formula d = p

theorem check_formula (d : Bar) : check d.formula = true ↔ d.Guard := by
  have parsed : parse (formula d) = some d := rfl
  simp only [Guard,check,parsed,guardb,Bool.and_eq_true,decide_eq_true_eq,ACA0.safe0_exact,
    ACA0.arithCheck_exact,and_true]

theorem exactCheck (p : Form) : check p = true ↔ Instance p := by
  constructor
  · unfold check
    split
    · simp
    · rename_i d _
      simp only [Bool.and_eq_true,decide_eq_true_eq,guardb,ACA0.safe0_exact,ACA0.arithCheck_exact]
      exact fun h => ⟨d,h⟩
  · rintro ⟨d,h,rfl⟩
    exact (check_formula d).mpr h

/-- A counterfeit progressiveness premise preserves all parsed fields.
Only the reconstruction of the complete instance detects the change. -/
theorem rejectsForged (d : Bar) :
    check (.imp (wfForm d.prec d.y d.x d.X)
      (.imp (.eq .zero .zero) (.all0 d.x d.body))) = false := by
  have parsed : parse (.imp (wfForm d.prec d.y d.x d.X)
      (.imp (.eq .zero .zero) (.all0 d.x d.body))) = some d := rfl
  rw [check,parsed]
  simp [formula,biAx,progForm]

theorem sound (p : Form) (h : Instance p) : Derives p := by
  obtain ⟨d,⟨a,b,c,e,f⟩,rfl⟩ := h
  exact .bi d.prec d.y d.x d.X d.body a b c e f

end Bar

def Guard : AxCertificate → Prop
  | .ind x p => SafeSubst0 x .zero p ∧ SafeSubst0 x (.succ (.var x)) p
  | .arithComp _ X (.all1 Y p) => (IsArith p ∧ X ≠ Y) ∧ X ∉ p.freeSetVars
  | .arithComp .. => False
  | a => a.Valid

def guardb : AxCertificate → Bool
  | .ind x p => safe0 x .zero p && safe0 x (.succ (.var x)) p
  | .arithComp _ X (.all1 Y p) =>
    arithCheck p && decide (X ≠ Y) && decide (X ∉ p.freeSetVars)
  | .arithComp .. => false
  | a => a.validb

theorem guardExact (a : AxCertificate) : guardb a = true ↔ Guard a := by
  cases a with
  | arithComp x X p => cases p <;> simp [Guard,guardb]
  | _ => simp [Guard,guardb]

theorem guardSound (a : AxCertificate) (h : Guard a) : Derives a.conclusion := by
  cases a with
  | k1 p q => exact .k1 p q
  | k2 p q r => exact .k2 p q r
  | k3 p q => exact .k3 p q
  | all0Dist x p q => exact .all0Dist x p q
  | all0Vacuous x p => exact .all0Vacuous x p h
  | all0Elim x t p => exact .all0Elim x t p h
  | all1Dist x p q => exact .all1Dist x p q
  | all1Vacuous x p => exact .all1Vacuous x p h
  | all1Elim x y p => exact .all1Elim x y p h
  | eqRefl t => exact .eqRefl t
  | eqSubst x t u p => exact .eqSubst x t u p h.1 h.2
  | pa1 t => exact .pa1 t
  | pa2 t u => exact .pa2 t u
  | pa3 t => exact .pa3 t
  | pa4 t u => exact .pa4 t u
  | pa5 t => exact .pa5 t
  | pa6 t u => exact .pa6 t u
  | ltZero t => exact .ltZero t
  | ltSucc t u => exact .ltSucc t u
  | ind x p => exact .ind x p h.1 h.2
  | arithComp x X p =>
    cases p with
    | all1 Y p => exact .pi11_ca x X Y p h.1.1 h.1.2 h.2
    | _ => exact False.elim h

def Valid : Certificate → Prop
  | .ax a => Guard a
  | .extra p => Bar.Instance p
  | .mp p q a b => ((Valid a ∧ Valid b) ∧ a.conclusion = .imp p q) ∧ b.conclusion = p
  | .gen0 _ p a | .gen1 _ p a => Valid a ∧ a.conclusion = p

def validb : Certificate → Bool
  | .ax a => guardb a
  | .extra p => Bar.check p
  | .mp p q a b => validb a && validb b &&
      decide (a.conclusion = .imp p q) && decide (b.conclusion = p)
  | .gen0 _ p a | .gen1 _ p a => validb a && decide (a.conclusion = p)

def Accepts (c : Certificate) (p : Form) := Valid c ∧ c.conclusion = p
def check (c : Certificate) (p : Form) := validb c && decide (c.conclusion = p)

theorem exactCheck (c : Certificate) (p : Form) : check c p = true ↔ Accepts c p := by
  have e : validb c = true ↔ Valid c := by
    induction c <;> simp_all [validb,Valid,Bar.exactCheck,guardExact]
  simp [check,Accepts,e]

theorem validSound (c : Certificate) (h : Valid c) : Derives c.conclusion := by
  induction c with
  | ax a => exact guardSound a h
  | extra p => exact Bar.sound p h
  | mp p q a b ih jh =>
    obtain ⟨⟨⟨ha,hb⟩,ea⟩,eb⟩ := h
    exact .mp (ea ▸ ih ha : Derives (.imp p q)) (eb ▸ jh hb)
  | gen0 x p a ih => exact .gen0 x (h.2 ▸ ih h.1 : Derives p)
  | gen1 x p a ih => exact .gen1 x (h.2 ▸ ih h.1 : Derives p)

theorem sound {c : Certificate} {p : Form} (h : Accepts c p) : Derives p :=
  h.2 ▸ validSound c h.1

theorem complete {p : Form} (h : Derives p) : ∃ c, Accepts c p := by
  induction h with
  | @mp p q _ _ ih jh =>
    obtain ⟨a,ha,ea⟩ := ih
    obtain ⟨b,hb,eb⟩ := jh
    exact ⟨.mp p q a b,⟨⟨⟨ha,hb⟩,ea⟩,eb⟩,rfl⟩
  | @gen0 x p _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨.gen0 x p a,ha,rfl⟩
  | @gen1 X p _ ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨.gen1 X p a,ha,rfl⟩
  | k1 p q => exact ⟨.ax (.k1 p q),trivial,rfl⟩
  | k2 p q r => exact ⟨.ax (.k2 p q r),trivial,rfl⟩
  | k3 p q => exact ⟨.ax (.k3 p q),trivial,rfl⟩
  | all0Dist x p q => exact ⟨.ax (.all0Dist x p q),trivial,rfl⟩
  | all0Vacuous x p h => exact ⟨.ax (.all0Vacuous x p),h,rfl⟩
  | all0Elim x t p h => exact ⟨.ax (.all0Elim x t p),h,rfl⟩
  | all1Dist x p q => exact ⟨.ax (.all1Dist x p q),trivial,rfl⟩
  | all1Vacuous X p h => exact ⟨.ax (.all1Vacuous X p),h,rfl⟩
  | all1Elim X Y p h => exact ⟨.ax (.all1Elim X Y p),h,rfl⟩
  | eqRefl t => exact ⟨.ax (.eqRefl t),trivial,rfl⟩
  | eqSubst x t u p a b => exact ⟨.ax (.eqSubst x t u p),⟨a,b⟩,rfl⟩
  | pa1 t => exact ⟨.ax (.pa1 t),trivial,rfl⟩
  | pa2 t u => exact ⟨.ax (.pa2 t u),trivial,rfl⟩
  | pa3 t => exact ⟨.ax (.pa3 t),trivial,rfl⟩
  | pa4 t u => exact ⟨.ax (.pa4 t u),trivial,rfl⟩
  | pa5 t => exact ⟨.ax (.pa5 t),trivial,rfl⟩
  | pa6 t u => exact ⟨.ax (.pa6 t u),trivial,rfl⟩
  | ltZero t => exact ⟨.ax (.ltZero t),trivial,rfl⟩
  | ltSucc t u => exact ⟨.ax (.ltSucc t u),trivial,rfl⟩
  | ind x p a b => exact ⟨.ax (.ind x p),⟨a,b⟩,rfl⟩
  | pi11_ca x X Y p a b c => exact ⟨.ax (.arithComp x X (.all1 Y p)),⟨⟨a,b⟩,c⟩,rfl⟩
  | bi r y x X p a b c d e =>
    exact ⟨.extra (biAx r y x X p),⟨⟨r,y,x,X,p⟩,⟨a,b,c,d,e⟩,rfl⟩,rfl⟩

/-- A set quantifier in the induction formula distinguishes the two
interpretations of the same stored axiom node. -/
theorem fullOnly (x Y : Nat) :
    let a := AxCertificate.ind x (.all1 Y (.mem (.var x) Y))
    guardb a = true ∧ a.validb = false := by
  exact ⟨rfl,rfl⟩

end L2Logic.Pi11CABI.Certificates
