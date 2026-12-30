import FiniteOrderAnalysis.Internal.ApertureDiagramMixedPR
import GradedClocks.Internal.ApertureRecognizer

/-! Arithmetic in a fixed finite Henkin diagram, modulo its own
numerical equality. A PR term is evaluated by the witnessed graph
of Formula.represent. This is not standard evaluation on names. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section

structure Base where
  level : Nat
  enough : 2 ≤ level
  table : Henkin level

def Base.eqv (B : Base) : Setoid NumTm where
  r := Equal B.table
  iseqv := ⟨Equal.refl B.enough,Equal.symm B.enough,Equal.trans B.enough⟩

def Q (B : Base) := Quotient B.eqv
variable {B : Base} {m n : Nat}

def lit (B : Base) (x : NumTm) : Q B := Quotient.mk B.eqv x
def raw (x : Q B) : NumTm := Classical.choose (Quotient.exists_rep x)

theorem lit_eq {x y : NumTm} : lit B x = lit B y ↔ Equal B.table x y :=
  ⟨Quotient.exact,@Quotient.sound _ B.eqv x y⟩

@[simp] theorem lit_raw (x : Q B) : lit B (raw x) = x := Classical.choose_spec (Quotient.exists_rep x)

theorem raw_lit (B : Base) (x : NumTm) : Equal B.table (raw (lit B x)) x :=
  lit_eq.mp (lit_raw _)

instance : Zero (Q B) := ⟨lit B .zero⟩
def S (x : Q B) : Q B := lit B (raw x).succ

@[simp] theorem lit_zero (B : Base) : lit B .zero = 0 := rfl
@[simp] theorem lit_next (B : Base) (x : NumTm) : lit B x.succ = S (lit B x) :=
  (lit_eq.mpr (Equal.atNext B.enough (raw_lit B x))).symm

@[simp] theorem S_ne_zero (x : Q B) : S x ≠ 0 :=
  fun e => notZero B.table B.enough _ (lit_eq.mp e)

@[simp] theorem S_inj {x y : Q B} : S x = S y ↔ x = y := by
  refine ⟨fun e => ?_,congrArg S⟩
  have p := lit_eq.mpr (Equal.before B.enough (lit_eq.mp e))
  simpa only [lit_raw] using p

abbrev Args (B : Base) (n : Nat) := Fin n → Q B

def eval (B : Base) (p : PR n) (xs : Args B n) : Q B :=
  lit B (Classical.choose (total B.table B.enough p (raw ∘ xs)))

theorem evaluates (p : PR n) (xs : Args B n) :
    Graph B.table p (raw ∘ xs) (raw (eval B p xs)) := by
  have h := Classical.choose_spec (total B.table B.enough p (raw ∘ xs))
  exact h.1.output B.enough (Equal.symm B.enough (raw_lit B _))

theorem atInputs (p : PR n) (xs : Terms n) :
    Graph B.table p xs (raw (eval B p (lit B ∘ xs))) :=
  (evaluates p _).input B.enough (fun i => raw_lit B (xs i))

theorem correct {p : PR n} {xs : Terms n} {y : NumTm} :
    Graph B.table p xs y ↔ eval B p (lit B ∘ xs) = lit B y := by
  have h := atInputs (B := B) p xs
  constructor
  · intro e
    simpa only [lit_raw] using lit_eq.mpr (unique B.enough h e)
  · intro e
    exact h.output B.enough (lit_eq.mp ((lit_raw _).trans e))

theorem output {p : PR n} {xs : Args B n} {y : NumTm}
    (h : Graph B.table p (raw ∘ xs) y) : eval B p xs = lit B y := by
  simpa only [lit_raw] using lit_eq.mpr (unique B.enough (evaluates p xs) h)

@[simp] theorem evZero (xs : Args B n) : eval B .zero xs = 0 :=
  output (y := .zero) (Equal.refl B.enough _)

@[simp] theorem evSucc (xs : Args B 1) : eval B .succ xs = S (xs 0) :=
  output (y := (raw (xs 0)).succ) (Equal.refl B.enough _)

@[simp] theorem evProj (i : Fin n) (xs : Args B n) : eval B (.proj i) xs = xs i :=
  (output (y := raw (xs i)) (p := .proj i) (xs := xs) (Equal.refl B.enough _)).trans (lit_raw _)

theorem evComp (p : PR m) (ps : Fin m → PR n) (xs : Args B n) :
    eval B (.comp p ps) xs = eval B p (fun j => eval B (ps j) xs) := by
  let v : Args B m := fun j => eval B (ps j) xs
  refine Eq.trans (output (y := raw (eval B p v)) ?_) (lit_raw _)
  exact (compGraph B.enough _ _ _ _).mpr ⟨raw ∘ v,fun i => evaluates _ _,evaluates _ _⟩

end
end Aperture.Names.Mixed.Numerics

