import L2Logic.CodedRCA0

/-! Certificate substitution for extensions of the two-sorted Hilbert calculus.
Search terms · proof compiler | extra axiom expansion | Δ₁ comprehension | RCA₀ into ACA₀
-/
set_option autoImplicit false
namespace L2Logic
open L2
open ACA0 (Certificate)

namespace ACA0.Certificate

/-- Replace each extra-axiom leaf by its proof, retaining every rule and formula. -/
def expand (leaf : Form → Certificate) : Certificate → Certificate
  | .ax a => .ax a
  | .extra p => leaf p
  | .mp p q a b => .mp p q (expand leaf a) (expand leaf b)
  | .gen0 x p a => .gen0 x p (expand leaf a)
  | .gen1 X p a => .gen1 X p (expand leaf a)

theorem expand_accepts {S T : Form → Prop} {leaf : Form → Certificate}
    (h : ∀ p, S p → (leaf p).Accepts T p) {c : Certificate} {p : Form}
    (a : c.Accepts S p) : (c.expand leaf).Accepts T p := by
  obtain ⟨v,rfl⟩ := a
  induction c with
  | ax _ => exact ⟨v,rfl⟩
  | extra p => exact h p v
  | mp p q a b iha ihb =>
    obtain ⟨⟨⟨va,vb⟩,ea⟩,eb⟩ := v
    obtain ⟨ua,fa⟩ := iha va
    obtain ⟨ub,fb⟩ := ihb vb
    exact ⟨⟨⟨⟨ua,ub⟩,fa.trans ea⟩,fb.trans eb⟩,rfl⟩
  | gen0 _ _ _ ih | gen1 _ _ _ ih =>
    obtain ⟨u,f⟩ := ih v.1
    exact ⟨⟨u,f.trans v.2⟩,rfl⟩

theorem weakenExtra {S T : Form → Prop} (h : ∀ p, S p → T p)
    {c : Certificate} {p : Form} (a : c.Accepts S p) : c.Accepts T p := by
  have unchanged : c.expand .extra = c := by
    clear a
    induction c <;> simp_all only [expand]
  rw [← unchanged]
  exact expand_accepts (leaf := .extra) (T := T) (fun q e => ⟨h q e,rfl⟩) a
end ACA0.Certificate

namespace RCA0

theorem toWKL {c : Certificate} {p : Form} (a : Accepts false c p) : Accepts true c p :=
  ⟨a.1, Certificate.weakenExtra (fun _ e => Or.inl (e.resolve_right (by simp))) a.2⟩

/-- Derive the exact Δ₁ implication by prefixing its premise to the
unconditional arithmetic comprehension instance with K and modus ponens. -/
def deltaProof (d : DeltaData) : Certificate :=
  let ca := CodedOmega.arithCA d.x d.X d.p
  .mp ca d.formula (.ax (.k1 ca (.all0 d.x (.iff d.p d.q)))) (.ax (.arithComp d.x d.X d.p))

theorem deltaProof_accepts (T : Form → Prop) {d : DeltaData} (v : d.Valid) :
    (deltaProof d).Accepts T d.formula :=
  ⟨⟨⟨⟨trivial,⟨sigmaArith _ v.1.1.1,v.1.2⟩⟩,rfl⟩,rfl⟩,rfl⟩

/-- The input tree may be malformed. Correctness only uses accepted trees. -/
def expandDelta (p : Form) : Certificate :=
  match readDelta p with
  | some d => deltaProof d
  | none => .extra p

theorem toACA (T : Form → Prop) {c : Certificate} {p : Form} (a : Accepts false c p) :
    (c.expand expandDelta).Accepts T p := by
  refine Certificate.expand_accepts ?_ a.2
  rintro q (⟨d,v,rfl⟩ | ⟨h,_⟩)
  · simp only [expandDelta, readDeltaFormula]
    exact deltaProof_accepts T v
  · contradiction

theorem arithmeticModel {R S : CodedOmega.Real} (h : CodedOmega.Compositional R S)
    (m : CodedOmega.ModelArithmeticComprehension S) : Model false R := by
  refine ⟨(deltaModelExact R).mpr ?_, by simp⟩
  rintro _ ⟨d,v,rfl⟩ a b _
  exact ACA0.axiomSound h m (.arithComp d.x d.X d.p (sigmaArith _ v.1.1.1) v.1.2) a b

end RCA0
end L2Logic
