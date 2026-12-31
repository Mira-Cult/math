import OrdinalAnalysisAdaptersPAMathlib436.TowerExhaustion

/-! The independently understood grammar {0, +, ω^(-)} and its actual
CNF normalizer. No proof predicate or arbitrary ordinal constant is part of
the grammar. The ordinary interpretation of each primitive is established
by the original CNF value lemmas. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersPAMathlib436.IntrinsicCNF
open OrdinalAnalysis BeeperPA.Ordinal
open _root_.Ordinal
open scoped _root_.Ordinal

abbrev signature : OperatorSignature where
  sortCount := 1
  symbols := [⟨[],0⟩,⟨[0],0⟩,⟨[0,0],0⟩]

abbrev Context := Fin signature.sortCount → Type
abbrev Term (Γ : Context) := OpenOperatorTerm signature Γ 0
abbrev Closed := Term (fun _ => Empty)

def zero {Γ : Context} : Term Γ := .app (⟨0, by decide⟩ : signature.Symbol) (fun i => nomatch i)
def pow {Γ : Context} (a : Term Γ) : Term Γ := .app (⟨1, by decide⟩ : signature.Symbol) (by
  intro i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  exact a)
def plus {Γ : Context} (a b : Term Γ) : Term Γ := .app (⟨2, by decide⟩ : signature.Symbol) (by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact a
  · refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    exact b)

def interpretation : OperatorInterpretation signature where
  Value _ := E0
  apply f args := by
    revert args
    refine Fin.cases ?_ (fun f' => ?_) f
    · intro _; exact E0.zero
    · refine Fin.cases ?_ (fun f'' => ?_) f'
      · intro args; exact E0.omegaPow (args ⟨0, by decide⟩)
      · refine Fin.cases ?_ (fun k => Fin.elim0 k) f''
        intro args; exact E0.add (args ⟨0, by decide⟩) (args ⟨1, by decide⟩)

@[simp] theorem evalZero {Γ : Context} (ρ : interpretation.Valuation Γ) : interpretation.evalOpen ρ zero = E0.zero := rfl
@[simp] theorem evalPow {Γ : Context} (ρ : interpretation.Valuation Γ) (a : Term Γ) : interpretation.evalOpen ρ (pow a) = E0.omegaPow (interpretation.evalOpen ρ a) := rfl
@[simp] theorem evalPlus {Γ : Context} (ρ : interpretation.Valuation Γ) (a b : Term Γ) : interpretation.evalOpen ρ (plus a b) = E0.add (interpretation.evalOpen ρ a) (interpretation.evalOpen ρ b) := rfl

/-- Canonical repeated-summand CNF uses a right-associated sum, including
its terminal zero. It has exactly the same finite operator grammar. -/
def encode : RawE0 → Closed
  | .zero => zero
  | .cons e r => plus (pow (encode e)) (encode r)

theorem evalEncode (a : RawE0) (ha : a.isCNF=true) : interpretation.eval (encode a) = (⟨a,ha⟩ : E0) := by
  induction a with
  | zero => rfl
  | cons e r ihe ihr =>
    have parts := E0.isCNF_tail ha
    change interpretation.evalOpen (fun _ x => nomatch x) (plus (pow (encode e)) (encode r)) = _
    rw [evalPlus, evalPow]
    change E0.add (E0.omegaPow (interpretation.eval (encode e))) (interpretation.eval (encode r)) = _
    rw [ihe parts.1,ihr parts.2]
    apply Subtype.ext
    apply RawE0.value_injective _ _ (E0.add (E0.omegaPow ⟨e,parts.1⟩) ⟨r,parts.2⟩).property ha
    change (E0.rawAdd (.cons e .zero) r).value = (RawE0.cons e r).value
    rw [RawE0.rawAdd_value (.cons e .zero) r parts.1 parts.2]
    simp [RawE0.value]

def normal (t : Closed) : Closed := encode (interpretation.eval t).val

def notationOrder : Order Closed where
  legal a := normal a = a
  before a b := (interpretation.eval a).val.ltb (interpretation.eval b).val = true

theorem evalNormal (a : Closed) : interpretation.eval (normal a) = interpretation.eval a :=
  evalEncode _ (interpretation.eval a).property

def intrinsic : Capability.Notation.IntrinsicOperatorGeneration interpretation (0 : Fin signature.sortCount)
    (fun a : E0 => some a.val.value) (fun a b : Ordinal.{0} => a < b) notationOrder where
  normalize a := some (normal a)
  domain _ := rfl
  normal a b h := by
    have he := Option.some.inj h
    subst b
    change normal (normal a) = normal a
    change encode (interpretation.eval (normal a)).val = normal a
    rw [evalNormal a]
    rfl
  legalExact a := by
    change normal a = a ↔ some (normal a) = some a
    exact ⟨congrArg some, Option.some.inj⟩
  valuePreserved a b h := by
    have he := Option.some.inj h
    subst b
    rw [evalNormal a]
  canonicalEquality a b ha hb := by
    constructor
    · intro h
      have he : interpretation.eval a = interpretation.eval b := by
        apply Subtype.ext
        exact RawE0.value_injective _ _ (interpretation.eval a).property (interpretation.eval b).property (Option.some.inj h)
      change normal a = a at ha
      change normal b = b at hb
      rw [←ha,←hb,normal,normal,he]
    · intro h; subst b; rfl
  compare a b v w _ _ hv hw := by
    have he := Option.some.inj hv
    have hf := Option.some.inj hw
    rw [←he,←hf]
    exact RawE0.compare_cnf _ _ (interpretation.eval a).property (interpretation.eval b).property

/-- This intrinsic grammar is not a replacement order guessed from its
syntax. Its canonical terms are isomorphic to the existing CNF order. -/
def canonicalIso : Capability.Notation.OrderIsomorphism notationOrder OrdinalAnalysisAdaptersPA436.e0Order where
  forward := {
    embed := fun a => interpretation.eval a.val
    injective := by
      intro a b h
      apply Subtype.ext
      have ha : normal a.val = a.val := a.property
      have hb : normal b.val = b.val := b.property
      have hv := congrArg (fun x : E0 => encode x.val) h
      exact ha.symm.trans (hv.trans hb)
    exact := fun _ _ => Iff.rfl
  }
  inverse a := ⟨encode a.val,by
    change encode (interpretation.eval (encode a.val)).val = encode a.val
    rw [evalEncode _ a.property]⟩
  leftInverse a := Subtype.ext a.property
  rightInverse a := evalEncode _ a.property

@[simp] theorem evalZeroValue {Γ : Context} (ρ : interpretation.Valuation Γ) :
    (interpretation.evalOpen ρ zero).val.value = 0 := rfl
@[simp] theorem evalPowValue {Γ : Context} (ρ : interpretation.Valuation Γ) (a : Term Γ) :
    (interpretation.evalOpen ρ (pow a)).val.value = ω ^ (interpretation.evalOpen ρ a).val.value := by
  rw [evalPow]
  simp [E0.omegaPow,RawE0.value]
@[simp] theorem evalPlusValue {Γ : Context} (ρ : interpretation.Valuation Γ) (a b : Term Γ) :
    (interpretation.evalOpen ρ (plus a b)).val.value = (interpretation.evalOpen ρ a).val.value + (interpretation.evalOpen ρ b).val.value := by
  rw [evalPlus]
  exact RawE0.rawAdd_value _ _ (interpretation.evalOpen ρ a).property (interpretation.evalOpen ρ b).property

def one {Γ : Context} : Term Γ := pow zero
def omega {Γ : Context} : Term Γ := pow one
def omegaSquared {Γ : Context} : Term Γ := pow (plus one one)
abbrev OneVariable : Context := fun _ => Unit
def naturalVariable : Term OneVariable := .var ()

def finiteValuation (ρ : interpretation.Valuation OneVariable) : Prop := (ρ 0 ()).val.value < ω

/-- Example of an ordinary symbolic inequality with an explicit condition
on the variable: ω + n < ω² for every finite n. -/
theorem omegaPlusFinite : Capability.Notation.SymbolicComparison interpretation finiteValuation
    (fun a b : E0 => a.val.value < b.val.value) (plus omega naturalVariable) omegaSquared where
  valid ρ h := by
    have hω : (ω : Ordinal.{0}) < ω ^ (2 : Ordinal.{0}) := by
      calc
        ω = ω ^ (1 : Ordinal.{0}) := (opow_one _).symm
        _ < ω ^ (2 : Ordinal.{0}) := (opow_lt_opow_iff_right one_lt_omega0).mpr (by
          simpa only [one_add_one_eq_two] using lt_add_one (1 : Ordinal.{0}))
    simp only [omega,omegaSquared,one,evalPlusValue,evalPowValue,evalZeroValue,opow_zero,opow_one,one_add_one_eq_two,naturalVariable,OperatorInterpretation.evalOpen]
    apply isPrincipal_add_omega0_opow
    · exact hω
    · exact h.trans hω

#print axioms evalEncode
#print axioms evalNormal
#print axioms intrinsic
#print axioms canonicalIso
#print axioms omegaPlusFinite
end OrdinalAnalysisAdaptersPAMathlib436.IntrinsicCNF
