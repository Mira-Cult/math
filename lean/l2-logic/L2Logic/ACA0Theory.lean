import L2Logic.IndexedAgreement
import L2Logic.CodedACA0
import L2Logic.Pi11CABI.Axioms

/-! The standard arithmetical-comprehension restriction of the existing
L2 Hilbert rule schemes. The logic and PA axiom formulas are exactly
the original Pi11CABI formulas; comprehension and induction are
restricted to arithmetic and the BI rule is not present. The generic
extension closure adds arbitrary extra sentence axioms, for example
the actual Goodstein totality sentence. -/
set_option autoImplicit false
namespace L2Logic.ACA0
open PALogic PALogic.Spec PALogic.Spec.PA PALogic.PATrace PALogic.PAControls L2Logic.L2

inductive Axiom : L2.Form→Prop where
  | k1   (p q : L2.Form) : Axiom (.imp p (.imp q p))
  | k2   (p q r : L2.Form) :
      Axiom (.imp (.imp p (.imp q r)) (.imp (.imp p q) (.imp p r)))
  | k3   (p q : L2.Form) :
      Axiom (.imp (.imp (.neg q) (.neg p)) (.imp p q))
  | all0Dist (x : Nat) (p q : L2.Form) :
      Axiom (.imp (.all0 x (.imp p q)) (.imp (.all0 x p) (.all0 x q)))
  | all0Vacuous (x : Nat) (p : L2.Form) (hx : x ∉ p.freeNumVars) :
      Axiom (.imp p (.all0 x p))
  | all0Elim (x : Nat) (t : Term) (p : L2.Form) (h : SafeSubst0 x t p) :
      Axiom (.imp (.all0 x p) (p.subst0 x t))
  | all1Dist (X : Nat) (p q : L2.Form) :
      Axiom (.imp (.all1 X (.imp p q)) (.imp (.all1 X p) (.all1 X q)))
  | all1Vacuous (X : Nat) (p : L2.Form) (hX : X ∉ p.freeSetVars) :
      Axiom (.imp p (.all1 X p))
  | all1Elim (X Y : Nat) (p : L2.Form) (h : SafeSubst1 X Y p) :
      Axiom (.imp (.all1 X p) (p.subst1 X Y))
  | eqRefl (t : Term) : Axiom (.eq t t)
  | eqSubst (x : Nat) (t u : Term) (p : L2.Form)
      (ht : SafeSubst0 x t p) (hu : SafeSubst0 x u p) :
      Axiom (.imp (.eq t u) (.imp (p.subst0 x t) (p.subst0 x u)))
  | pa1 (t : Term) : Axiom (.neg (.eq (.succ t) .zero))
  | pa2 (t u : Term) : Axiom (.imp (.eq (.succ t) (.succ u)) (.eq t u))
  | pa3 (t : Term) : Axiom (.eq (.add t .zero) t)
  | pa4 (t u : Term) : Axiom (.eq (.add t (.succ u)) (.succ (.add t u)))
  | pa5 (t : Term) : Axiom (.eq (.mul t .zero) .zero)
  | pa6 (t u : Term) : Axiom (.eq (.mul t (.succ u)) (.add (.mul t u) t))
  | ltZero (t : Term) : Axiom (.neg (.lt t .zero))
  | ltSucc (t u : Term) :
      Axiom (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u)))
  | ind (x : Nat) (p : L2.Form)
      (harith : IsArith p) (h0 : SafeSubst0 x .zero p) (hs : SafeSubst0 x (.succ (.var x)) p) :
      Axiom (L2.inductionAx x p)

  | arithComp (x X : Nat) (p : L2.Form) (harith : IsArith p) (fresh : X∉p.freeSetVars) :
      Axiom (CodedOmega.arithCA x X p)

/-- Minimal standard Hilbert closure over the given axiom predicate. -/
inductive Derives (T : L2.Form→Prop) : L2.Form→Prop where
  | ax {p : L2.Form} : Axiom p → Derives T p
  | extra {p : L2.Form} : T p → Derives T p
  | mp {p q : L2.Form} : Derives T (.imp p q) → Derives T p → Derives T q
  | gen0 (x : Nat) {p : L2.Form} : Derives T p → Derives T (.all0 x p)
  | gen1 (X : Nat) {p : L2.Form} : Derives T p → Derives T (.all1 X p)

def Valid (R : CodedOmega.Real) (p : L2.Form) : Prop :=
  ∀ (a : Env) (b : IndexEnv Nat), p.holdsIndexed (CodedOmega.member R) a b

/-- Only the particular comprehension instance, if any, is used. -/
theorem axiomSoundUnder {R : CodedOmega.Real}
    {p : L2.Form} (d : Axiom p)
    (comp : ∀ x X q, p=CodedOmega.arithCA x X q → IsArith q →
      X∉q.freeSetVars → Valid R (CodedOmega.arithCA x X q)) : Valid R p := by
  cases d with
  | k1 _ _ =>
    exact fun _ _ hp _ => hp
  | k2 _ _ _ =>
    exact fun _ _ hpqr hpq hp => hpqr hp (hpq hp)
  | k3 _ _ =>
    exact fun _ _ hnqnp hp => Classical.byContradiction fun hnq => hnqnp hnq hp
  | all0Dist _ _ _ =>
    exact fun env0 env1 hall hp v => hall v (hp v)
  | all0Vacuous x p hx =>
    exact fun env0 env1 hp v => (Indexed.holds_update0_of_not_mem (CodedOmega.member R) p x v hx env0 env1).mpr hp
  | all0Elim x t p hs =>
    exact fun env0 env1 hall => (Indexed.holds_subst0 (CodedOmega.member R) p x t hs env0 env1).mpr (hall (t.eval env0))
  | all1Dist _ _ _ =>
    exact fun env0 env1 hall hp S => hall S (hp S)
  | all1Vacuous X p hX =>
    exact fun env0 env1 hp S => (Indexed.holds_update1_of_not_mem (CodedOmega.member R) p X S hX env0 env1).mpr hp
  | all1Elim X Y p hs =>
    exact fun env0 env1 hall => (Indexed.holds_subst1 (CodedOmega.member R) p X Y hs env0 env1).mpr (hall (env1 Y))
  | eqRefl _ =>
    exact fun _ _ => rfl
  | eqSubst x t u p ht hu =>
    intro env0 env1 heq hpt
    have h1 := (Indexed.holds_subst0 (CodedOmega.member R) p x t ht env0 env1).mp hpt
    change t.eval env0 = u.eval env0 at heq
    rw [heq] at h1
    exact (Indexed.holds_subst0 (CodedOmega.member R) p x u hu env0 env1).mpr h1
  | pa1 _ =>
    intro env0 _; simp [L2.Form.holdsIndexed, PALogic.Spec.PA.Term.eval]
  | pa2 _ _ =>
    intro env0 _ h; simp [L2.Form.holdsIndexed, PALogic.Spec.PA.Term.eval] at h ⊢; omega
  | pa3 _ =>
    intro env0 _; simp [L2.Form.holdsIndexed, PALogic.Spec.PA.Term.eval]
  | pa4 _ _ =>
    intro env0 _; simp [L2.Form.holdsIndexed, PALogic.Spec.PA.Term.eval]; omega
  | pa5 _ =>
    intro env0 _; simp [L2.Form.holdsIndexed, PALogic.Spec.PA.Term.eval]
  | pa6 _ _ =>
    intro env0 _; simp [L2.Form.holdsIndexed, PALogic.Spec.PA.Term.eval, Nat.mul_succ]
  | ltZero _ =>
    intro env0 _; simp [L2.Form.holdsIndexed, PALogic.Spec.PA.Term.eval]
  | ltSucc t u =>
    intro env0 env1
    rw [Indexed.l2_iff_holds, Indexed.l2_or_holds]
    simp only [L2.Form.holdsIndexed, PALogic.Spec.PA.Term.eval]
    omega
  | ind x p _ h0 hs =>
    intro env0 env1 hp0 hps v
    have hbase : p.holdsIndexed (CodedOmega.member R) (env0.update x 0) env1 :=
      (Indexed.holds_subst0 (CodedOmega.member R) p x .zero h0 env0 env1).mp hp0
    have hstep : ∀ n : Nat,
        p.holdsIndexed (CodedOmega.member R) (env0.update x n) env1 → p.holdsIndexed (CodedOmega.member R) (env0.update x (n + 1)) env1 := by
      intro n hn
      have hsn := (Indexed.holds_subst0 (CodedOmega.member R) p x (.succ (.var x)) hs (env0.update x n) env1).mp (hps n hn)
      simp only [PALogic.Spec.PA.Term.eval, PALogic.Spec.PA.Env.update, ite_true] at hsn
      rwa [PAControls.env_update_idem] at hsn
    induction v with
    | zero => exact hbase
    | succ n ih => exact hstep n ih

  | arithComp x X p ha fresh =>
    exact comp x X p rfl ha fresh

theorem axiomSound {R S : CodedOmega.Real} (h : CodedOmega.Compositional R S)
    (comp : CodedOmega.ModelArithmeticComprehension S) {p : L2.Form}
    (d : Axiom p) : Valid R p :=
  axiomSoundUnder d (fun x X q _ ha fresh =>
    Indexed.indexedValid_of_coded h (fun a b=>comp q ha a b x X fresh))

theorem sound {R S : CodedOmega.Real} (h : CodedOmega.Compositional R S)
    (comp : CodedOmega.ModelArithmeticComprehension S)
    {T : L2.Form→Prop} (extraSound : ∀ p, T p→Valid R p) {p : L2.Form}
    (d : Derives T p) : Valid R p := by
  induction d with
  | ax ha => exact axiomSound h comp ha
  | extra he => exact extraSound _ he
  | mp _ _ ih jh => exact fun a b=>ih a b (jh a b)
  | gen0 x _ ih => exact fun a b v=>ih (a.update x v) b
  | gen1 X _ ih => exact fun a b v=>ih a (IndexEnv.update b X v)

theorem codedSound {R S : CodedOmega.Real} (h : CodedOmega.Compositional R S)
    (comp : CodedOmega.ModelArithmeticComprehension S)
    {T : L2.Form→Prop} (extraSound : ∀ p, T p→∀ a b, CodedOmega.Sat S a b p)
    {p : L2.Form} (d : Derives T p) : ∀ a b, CodedOmega.Sat S a b p := by
  have v := sound h comp (fun p hp=>Indexed.indexedValid_of_coded h (extraSound p hp)) d
  intro a b
  exact (CodedOmega.adequacy h p a b).mpr ((Indexed.codedEquivalent R p a b).mpr (v _ _))

#print axioms axiomSound
#print axioms codedSound
end L2Logic.ACA0
