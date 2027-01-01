import L2Logic.NumberRenaming
import L2Logic.RCA0Certificate

/-! The original restricted RCA source checker is preserved by the
generic L2 number-variable renaming. The additional proofs track the
literal bounded, prenex, induction and Δ₁ comprehension guards. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace L2Logic.RCA0.Rename
open L2Logic.L2 L2Logic.NumberRenaming
open PALogic.Spec.PA (Term)
open L2Logic.ACA0 (AxCertificate Certificate)
variable (f : Nat → Nat)

theorem boundedRename (inj : Function.Injective f) (p : Form) : Bounded p → Bounded (form f p) := by
  fun_induction boundedCheck p <;>
    simp_all [Bounded,form,term,memMap f inj]

theorem boundedSigma (p : Form) : Bounded p → SigmaOne p := by
  fun_induction sigmaCheck p <;> simp_all [SigmaOne]

theorem boundedPi (p : Form) : Bounded p → PiOne p := by
  fun_induction piCheck p <;> simp_all [PiOne]

theorem sigmaRename (inj : Function.Injective f) (p : Form) : SigmaOne p → SigmaOne (form f p) := by
  fun_induction sigmaCheck p <;> simp_all [SigmaOne,form,boundedRename f inj]
  · intro h
    rcases h with h|h
    · exact Or.inl (boundedRename f inj _ h)
    · exact Or.inr (by solve_by_elim)
  · intro h
    exact boundedSigma _ (boundedRename f inj _ h)

theorem piRename (inj : Function.Injective f) (p : Form) : PiOne p → PiOne (form f p) := by
  fun_induction piCheck p <;> simp_all [PiOne,form,boundedRename f inj]
  · intro h
    rcases h with h|h
    · exact Or.inl (boundedRename f inj _ h)
    · exact Or.inr (by solve_by_elim)
  · intro h
    exact boundedPi _ (boundedRename f inj _ h)

theorem axAllowed (inj : Function.Injective f) (a : AxCertificate) : Allowed a → Allowed (ax f a) := by
  cases a <;> simp [Allowed,ax]
  exact sigmaRename f inj _

theorem deltaRename (inj : Function.Injective f) (p : Form) : DeltaAxiom p → DeltaAxiom (form f p) := by
  rintro ⟨d,h,rfl⟩
  refine ⟨⟨f d.x,d.X,form f d.p,form f d.q⟩,?_,?_⟩
  · exact ⟨⟨⟨sigmaRename f inj _ h.1.1.1,piRename f inj _ h.1.1.2⟩,
      by simpa using h.1.2⟩,by simpa using h.2⟩
  · simp [DeltaData.formula,form,term,Form.iff,Form.and,Form.ex1,L2Logic.CodedOmega.arithCA]

theorem derives (inj : Function.Injective f) {p : Form} (d : Derives false p) : Derives false (form f p) := by
  induction d with
  | ax a h ok =>
    rw [← axConclusion f inj a]
    exact .ax (ax f a) (axValid f inj a h) (axAllowed f inj a ok)
  | extra h =>
    rcases h with ⟨d,hd,rfl⟩|⟨h,_⟩
    · exact .extra (.inl (deltaRename f inj _ ⟨d,hd,rfl⟩))
    · contradiction
  | mp _ _ ih jh => exact .mp ih jh
  | gen0 x _ ih => exact .gen0 (f x) ih
  | gen1 X _ ih => exact .gen1 X ih

theorem extraRename (inj : Function.Injective f) (p : Form) :
    Extra false p → Extra false (form f p) := by
  intro h
  rcases h with h|⟨h,_⟩
  · exact .inl (deltaRename f inj p h)
  · contradiction

theorem certificateRestricted (inj : Function.Injective f) (c : Certificate)
    (h : Restricted c) : Restricted (certificate f c) := by
  induction c with
  | ax a => exact axAllowed f inj a h
  | extra p => trivial
  | mp p q a b ih jh => exact ⟨ih h.1,jh h.2⟩
  | gen0 x p c ih | gen1 x p c ih => exact ih h

/-- Every actually checked RCA₀ proof tree is translated into another
checked literal tree by the fixed syntax recursion. -/
theorem checkPreserved (inj : Function.Injective f) (c : Certificate) (p : Form)
    (h : check false c p = true) : check false (certificate f c) (form f p) = true := by
  obtain ⟨hr,hv,hc⟩ := (checkExact false c p).mp h
  exact (checkExact false (certificate f c) (form f p)).mpr
    ⟨certificateRestricted f inj c hr,certificateValid f inj (extraRename f inj) c hv,
      (certificateConclusion f inj c).trans (congrArg (form f) hc)⟩

#print axioms derives
#print axioms checkPreserved
end L2Logic.RCA0.Rename
