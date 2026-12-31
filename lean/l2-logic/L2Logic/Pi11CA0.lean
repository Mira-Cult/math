import L2Logic.ACA0Certificate

/-! Π¹₁-CA₀ as the arithmetical-induction Hilbert calculus with
arbitrary finite universal set-quantifier prefixes in comprehension.
No general bar-induction rule or unrestricted second-order induction
is admitted. -/
set_option autoImplicit false
namespace L2Logic.Pi11CA0
open L2Logic.L2

def Pi11 : Form → Prop
  | .all1 _ p => Pi11 p
  | p => IsArith p

def pi11Check : Form → Bool
  | .all1 _ p => pi11Check p
  | p => ACA0.arithCheck p

theorem pi11Exact (p : Form) : pi11Check p=true ↔ Pi11 p := by
  fun_induction pi11Check p <;> simp_all [Pi11,ACA0.arithCheck_exact]

structure Data where
  x : Nat
  X : Nat
  p : Form

def Data.formula (d : Data) : Form := CodedOmega.arithCA d.x d.X d.p

def Data.Valid (d : Data) : Prop := Pi11 d.p ∧ d.X∉d.p.freeSetVars

def Data.validb (d : Data) : Bool := pi11Check d.p && decide (d.X∉d.p.freeSetVars)

theorem Data.validbExact (d : Data) : d.validb=true ↔ d.Valid := by
  simp [Data.validb,Data.Valid,pi11Exact]

def readData : Form → Option Data
  | .neg (.all1 X (.neg (.all0 x (.neg (.imp (.imp (.mem _ _) p) (.neg _)))))) =>
    some ⟨x,X,p⟩
  | _ => none

theorem readDataFormula (d : Data) : readData d.formula=some d := by
  cases d
  rfl

def Extra (p : Form) : Prop := ∃ d : Data, d.Valid ∧ d.formula=p

def extraCheck (p : Form) : Bool :=
  match readData p with
  | some d => d.validb && decide (d.formula=p)
  | none => false

theorem extraExact (p : Form) : extraCheck p=true ↔ Extra p := by
  constructor
  · intro h
    unfold extraCheck at h
    split at h
    · rename_i d hd
      simp only [Bool.and_eq_true,decide_eq_true_eq,Data.validbExact] at h
      exact ⟨d,h⟩
    · contradiction
  · rintro ⟨d,h,rfl⟩
    simp [extraCheck,readDataFormula,d.validbExact.mpr h]

abbrev Derives := ACA0.Derives Extra
abbrev Accepts := ACA0.Certificate.Accepts Extra
abbrev check := ACA0.Certificate.check extraCheck

def ModelComprehension (S : CodedOmega.Real) : Prop :=
  ∀ p : Form, Pi11 p → ∀ a b x X, X∉p.freeSetVars →
    CodedOmega.Sat S a b (CodedOmega.arithCA x X p)

theorem modelExact {R S : CodedOmega.Real} (h : CodedOmega.Compositional R S) :
    ModelComprehension S ↔
      ∀ p : Form, Pi11 p → ∀ a b x,
        ∃ i, ∀ n, CodedOmega.member R i n ↔ CodedOmega.Sat S ((x,n)::a) b p := by
  constructor
  · intro m p hp a b x
    let X := PALogic.PAControls.freshVar p.freeSetVars
    have fresh : X∉p.freeSetVars := PALogic.PAControls.freshVar_not_mem _
    exact (CodedOmega.comprehensionAxExact h p a b x X fresh).mp (m p hp a b x X fresh)
  · intro m p hp a b x X fresh
    exact (CodedOmega.comprehensionAxExact h p a b x X fresh).mpr (m p hp a b x)

theorem arithPi11 (p : Form) : IsArith p → Pi11 p := by
  cases p <;> simp [IsArith,Pi11]

theorem codedSound {R S : CodedOmega.Real} (h : CodedOmega.Compositional R S)
    (m : ModelComprehension S) {p : Form} (d : Derives p) :
    ∀ a b, CodedOmega.Sat S a b p :=
  ACA0.codedSound h
    (fun q ha => m q (arithPi11 q ha))
    (fun _ hq => by
      obtain ⟨d,hd,rfl⟩ := hq
      intro a b
      exact m d.p hd.1 a b d.x d.X hd.2) d

theorem checkExact (c : ACA0.Certificate) (p : Form) :
    check c p=true ↔ Accepts c p :=
  ACA0.Certificate.checkExact extraExact c p

theorem derivesIffCheck (p : Form) : Derives p ↔ ∃ c, check c p=true := by
  constructor
  · intro d
    obtain ⟨c,h,e⟩ := ACA0.Certificate.complete extraExact d
    exact ⟨c,by simp [check,ACA0.Certificate.check,h,e]⟩
  · rintro ⟨c,h⟩
    exact ACA0.Certificate.acceptsSound extraExact ((checkExact c p).mp h)

#print axioms pi11Exact
#print axioms extraExact
#print axioms modelExact
#print axioms codedSound
#print axioms checkExact
#print axioms derivesIffCheck
end L2Logic.Pi11CA0
