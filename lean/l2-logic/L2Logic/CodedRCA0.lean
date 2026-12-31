import L2Logic.RCA0Certificate

/-! Soundness is relative to the actual indexed set roster, requiring
only Δ₁ comprehension and (for WKL₀) the branch property. No closure
under arbitrary arithmetic formulas is assumed. Natural numbers are
standard, so every admitted numerical induction instance is valid. -/
set_option autoImplicit false
namespace L2Logic.RCA0
open L2Logic.L2
open PALogic.Spec.PA (Env)
open ACA0 (AxCertificate Certificate Valid)

def ModelDelta (R : CodedOmega.Real) : Prop :=
  ∀ d : DeltaData, d.Valid → ∀ (a : Env) (b : IndexEnv Nat),
    (∀ n, d.p.holdsIndexed (CodedOmega.member R) (a.update d.x n) b ↔
      d.q.holdsIndexed (CodedOmega.member R) (a.update d.x n) b) →
    ∃ i, ∀ n, CodedOmega.member R i n ↔
      d.p.holdsIndexed (CodedOmega.member R) (a.update d.x n) b

def Model (wkl : Bool) (R : CodedOmega.Real) : Prop :=
  ModelDelta R ∧ (wkl=true → WKL0.HasWKL R)

theorem deltaFormulaExact (R : CodedOmega.Real) (d : DeltaData)
    (fresh : d.X∉d.p.freeSetVars) (a : Env) (b : IndexEnv Nat) :
    d.formula.holdsIndexed (CodedOmega.member R) a b ↔
      ((∀ n, d.p.holdsIndexed (CodedOmega.member R) (a.update d.x n) b ↔
          d.q.holdsIndexed (CodedOmega.member R) (a.update d.x n) b) →
        ∃ i, ∀ n, CodedOmega.member R i n ↔
          d.p.holdsIndexed (CodedOmega.member R) (a.update d.x n) b) := by
  simp only [DeltaData.formula, Form.holdsIndexed, Indexed.l2_iff_holds,
    CodedOmega.arithCA, Indexed.l2_ex1_holds,
    PALogic.Spec.PA.Term.eval, PALogic.Spec.PA.Env.update, IndexEnv.update,ite_true]
  have hide (n i : Nat) :
      d.p.holdsIndexed (CodedOmega.member R) (a.update d.x n) (b.update d.X i) ↔
      d.p.holdsIndexed (CodedOmega.member R) (a.update d.x n) b :=
    Indexed.holds_update1_of_not_mem (CodedOmega.member R) d.p d.X i fresh _ _
  simp only [hide]

theorem deltaModelExact (R : CodedOmega.Real) :
    ModelDelta R ↔ ∀ p, DeltaAxiom p → Valid R p := by
  constructor
  · intro m p ax a b
    obtain ⟨d,h,e⟩ := ax
    rw [←e]
    exact (deltaFormulaExact R d h.1.2 a b).mpr (m d h a b)
  · intro m d h a b hEq
    exact (deltaFormulaExact R d h.1.2 a b).mp (m d.formula ⟨d,h,rfl⟩ a b) hEq

private theorem notComprehension (a : AxCertificate) (h : Allowed a)
    (x X : Nat) (q : Form) :
    a.conclusion ≠ CodedOmega.arithCA x X q := by
  cases a <;> simp_all [Allowed,ACA0.AxCertificate.conclusion,CodedOmega.arithCA,
    L2Logic.L2.inductionAx,Form.ex1,Form.iff,Form.and]

theorem axiomSound (R : CodedOmega.Real) (a : AxCertificate)
    (v : a.Valid) (h : Allowed a) : Valid R a.conclusion :=
  ACA0.axiomSoundUnder (a.sound (a.validbExact.mpr v)) (fun x X q e _ _ =>
    False.elim (notComprehension a h x X q e))

theorem sound {wkl : Bool} {R : CodedOmega.Real} (m : Model wkl R)
    {p : Form} (d : Derives wkl p) : Valid R p := by
  induction d with
  | ax a v h => exact axiomSound R a v h
  | extra h =>
    rcases h with h|⟨enabled,rfl⟩
    · exact (deltaModelExact R).mp m.1 _ h
    · exact fun a b => (WKL0.sentenceExact R a b).mpr (m.2 enabled)
  | mp _ _ ih jh => exact fun a b=>ih a b (jh a b)
  | gen0 x _ ih => exact fun a b v=>ih (a.update x v) b
  | gen1 X _ ih => exact fun a b v=>ih a (b.update X v)

theorem codedSound {wkl : Bool} {R S : CodedOmega.Real} (h : CodedOmega.Compositional R S)
    (m : Model wkl R) {p : Form} (d : Derives wkl p) :
    ∀ a b, CodedOmega.Sat S a b p := by
  have v := sound m d
  intro a b
  exact (CodedOmega.adequacy h p a b).mpr ((Indexed.codedEquivalent R p a b).mpr (v _ _))

theorem checkedCodedSound {wkl : Bool} {R S : CodedOmega.Real} (h : CodedOmega.Compositional R S)
    (m : Model wkl R) {c : Certificate} {p : Form} (a : check wkl c p=true) :
    ∀ n s, CodedOmega.Sat S n s p :=
  codedSound h m (acceptsSound ((checkExact wkl c p).mp a))

#print axioms deltaFormulaExact
#print axioms deltaModelExact
#print axioms axiomSound
#print axioms sound
#print axioms codedSound
#print axioms checkedCodedSound
end L2Logic.RCA0
