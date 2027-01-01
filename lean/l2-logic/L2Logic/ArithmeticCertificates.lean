import L2Logic.ACA0Certificate
import L2Logic.ACA0PAEmbedding
import PALogic.ProofCertificate
import L2Logic.Pi11CABI.Soundness

/-! # The arithmetic fragment of the ACA₀ certificate checker

Search terms · PA Hilbert tree translation | certificate embedding | arithmetic conservation

`pa_embeds_in_aca0` works on derivability. Here the compiler operates
on the actual unchecked trees. The two checkers agree even on failed
substitution guards, malformed proof trees and mismatched conclusions.
The target may admit extra axioms. The compiler never emits one.
-/
set_option autoImplicit false

namespace L2Logic.ACA0.Certificate
open PALogic.Spec L2

def ofPACert : PA.Certificate → Certificate
  | .mp p q c d => .mp (ofPA p) (ofPA q) (ofPACert c) (ofPACert d)
  | .gen x p c => .gen0 x (ofPA p) (ofPACert c)
  | .k1 p q => .ax (.k1 (ofPA p) (ofPA q))
  | .k2 p q r => .ax (.k2 (ofPA p) (ofPA q) (ofPA r))
  | .k3 p q => .ax (.k3 (ofPA p) (ofPA q))
  | .allDist x p q => .ax (.all0Dist x (ofPA p) (ofPA q))
  | .allVacuous x p => .ax (.all0Vacuous x (ofPA p))
  | .allElim x t p => .ax (.all0Elim x t (ofPA p))
  | .eqRefl t => .ax (.eqRefl t)
  | .eqSubst x t u p => .ax (.eqSubst x t u (ofPA p))
  | .pa1 t => .ax (.pa1 t)
  | .pa2 t u => .ax (.pa2 t u)
  | .pa3 t => .ax (.pa3 t)
  | .pa4 t u => .ax (.pa4 t u)
  | .pa5 t => .ax (.pa5 t)
  | .pa6 t u => .ax (.pa6 t u)
  | .ltZero t => .ax (.ltZero t)
  | .ltSucc t u => .ax (.ltSucc t u)
  | .ind x p => .ax (.ind x (ofPA p))

theorem ofPA_inj (p q : PA.Form) : ofPA p = ofPA q ↔ p = q := by
  induction p generalizing q <;> cases q <;> simp_all [ofPA]

theorem conclusion_ofPACert (c : PA.Certificate) :
    (ofPACert c).conclusion = ofPA c.conclusion := by
  cases c <;> try rfl
  · exact congrArg (L2.Form.imp (.all0 _ _)) (ofPA_subst0 _ _ _).symm
  · simp only [ofPACert, conclusion, AxCertificate.conclusion, PA.Certificate.conclusion,
      ofPA, ofPA_subst0]
  · exact (Pi11Controls.ofPA_inductionAx _ _).symm

theorem valid_ofPACert (T : L2.Form → Prop) (c : PA.Certificate) :
    Valid T (ofPACert c) ↔ c.Valid := by
  induction c with
  | mp p q c d ih jh =>
    change (((Valid T (ofPACert c) ∧ Valid T (ofPACert d)) ∧
      (ofPACert c).conclusion = ofPA (.imp p q)) ∧ (ofPACert d).conclusion = ofPA p) ↔ _
    simp only [ih, jh, conclusion_ofPACert, ofPA_inj, PA.Certificate.Valid, and_assoc]
  | gen x p c ih =>
    simp only [ofPACert, Valid, ih, conclusion_ofPACert, ofPA_inj, PA.Certificate.Valid]
  | ind x p =>
    simp only [ofPACert, Valid, AxCertificate.Valid, CodedOmega.Arithmetic.ofPA_arith,
      true_and, ofPA_safeSubst0, PA.Certificate.Valid]
  | _ =>
    simp only [ofPACert, Valid, AxCertificate.Valid, ofPA_freeNumVars,
      ofPA_safeSubst0, PA.Certificate.Valid]

theorem accepts_ofPACert (T : L2.Form → Prop) (c : PA.Certificate) (p : PA.Form) :
    Accepts T (ofPACert c) (ofPA p) ↔ c.Accepts p := by
  rw [Accepts, valid_ofPACert, conclusion_ofPACert, ofPA_inj, PA.Certificate.Accepts]

theorem check_ofPACert (extra : L2.Form → Bool) (c : PA.Certificate) (p : PA.Form) :
    check extra (ofPACert c) (ofPA p) = c.check p := by
  apply Bool.eq_iff_iff.mpr
  exact (checkExact (T := fun f => extra f = true) (fun _ => Iff.rfl) _ _).trans
    ((accepts_ofPACert _ c p).trans (PA.Certificate.check_exact _ _).symm)

end L2Logic.ACA0.Certificate

namespace L2Logic.ACA0
open PALogic.Spec PALogic.PAControls L2

/-- The shared axioms use the existing full-model soundness theorem
for Π¹₁-CA + BI. Arithmetic comprehension has its own syntax here,
so verify it directly by giving the set of all satisfying numbers. -/
theorem Axiom.fullSound {p : L2.Form} (h : Axiom p) : L2.SentenceTrue p := by
  cases h with
  | k1 p q => exact pi11_cabi_sound (.k1 p q)
  | k2 p q r => exact pi11_cabi_sound (.k2 p q r)
  | k3 p q => exact pi11_cabi_sound (.k3 p q)
  | all0Dist x p q => exact pi11_cabi_sound (.all0Dist x p q)
  | all0Vacuous x p hx => exact pi11_cabi_sound (.all0Vacuous x p hx)
  | all0Elim x t p ht => exact pi11_cabi_sound (.all0Elim x t p ht)
  | all1Dist X p q => exact pi11_cabi_sound (.all1Dist X p q)
  | all1Vacuous X p hX => exact pi11_cabi_sound (.all1Vacuous X p hX)
  | all1Elim X Y p hY => exact pi11_cabi_sound (.all1Elim X Y p hY)
  | eqRefl t => exact pi11_cabi_sound (.eqRefl t)
  | eqSubst x t u p ht hu => exact pi11_cabi_sound (.eqSubst x t u p ht hu)
  | pa1 t => exact pi11_cabi_sound (.pa1 t)
  | pa2 t u => exact pi11_cabi_sound (.pa2 t u)
  | pa3 t => exact pi11_cabi_sound (.pa3 t)
  | pa4 t u => exact pi11_cabi_sound (.pa4 t u)
  | pa5 t => exact pi11_cabi_sound (.pa5 t)
  | pa6 t u => exact pi11_cabi_sound (.pa6 t u)
  | ltZero t => exact pi11_cabi_sound (.ltZero t)
  | ltSucc t u => exact pi11_cabi_sound (.ltSucc t u)
  | ind x p _ h0 hs => exact pi11_cabi_sound (.ind x p h0 hs)
  | arithComp x X p _ fresh =>
    intro a b
    rw [CodedOmega.arithCA, Pi11Controls.l2_ex1_holds]
    let S : Nat → Prop := fun n => p.holds (a.update x n) b
    refine ⟨S, fun n => ?_⟩
    rw [Pi11Controls.l2_iff_holds, Pi11Controls.holds_update1_of_not_mem p X S fresh]
    change (b.update X S) X ((a.update x n) x) ↔ S n
    simp only [SetEnv.update, PA.Env.update, ite_true]

theorem Derives.fullSound {T : L2.Form → Prop} (truth : ∀ q, T q → L2.SentenceTrue q)
    {p : L2.Form} (d : Derives T p) : L2.SentenceTrue p := by
  induction d with
  | ax h => exact h.fullSound
  | extra h => exact truth _ h
  | mp _ _ h k => exact fun a b => h a b (k a b)
  | gen0 x _ h => exact fun a b n => h (a.update x n) b
  | gen1 X _ h => exact fun a b S => h a (b.update X S)

/-- The fragment uses exactly the scope and binder checks of the PA
positive-formula completeness proof. -/
def closedPositive (p : PA.Form) : Prop :=
  ∃ P : PosForm, P.toForm = p ∧ P.toForm.freeVars = [] ∧ P.WellScoped

theorem Derives.positiveConservation {T : L2.Form → Prop}
    (truth : ∀ q, T q → L2.SentenceTrue q)
    {p : PA.Form} (hp : closedPositive p) (d : Derives T (ofPA p)) :
    PA.Derives p := by
  obtain ⟨P, rfl, closed, hw⟩ := hp
  exact P.sigma1_complete closed hw
    ((ofPA_sentenceTrue_iff _).mp (d.fullSound truth) env0)

end L2Logic.ACA0
