import FiniteOrderCollapsing.Structural.OperatorCertificate
import FiniteOrderCollapsing.Certified.TypeNormalizationCertificate
/-! Independent typing certificate with a bounded certificate for each
hereditary specialization. Checking recursively verifies the finite
syntax and the supplied type-reduction tree, rather than computing `inst`.
This is an optional presentation layer for PR-oriented legality. -/
namespace FiniteTrace.CertifiedOperator
open Aperture.Tier Aperture.Tier.Native
open OperatorCertificate (Cert)
open TypeNormalizationCertificate (certificate)

inductive Evidence where
  | var
  | lam (b : Evidence)
  | app (f x : Evidence)
  | draw
  | gen (b : Evidence)
  | spec (b : Evidence) (norm : TypeNormalizationCertificate.Cert)
  deriving Repr, DecidableEq

def verify (g : Nat) (Γ : List Ty) (e : Cert) : Evidence → Option Ty
  | .var => match e with | .var i => Γ[i]? | _ => none
  | .draw => match e with | .draw => some N | _ => none
  | .lam pr => match e with
      | .lam a b => (verify g (a::Γ) b pr).map (.arr a)
      | _ => none
  | .app pf px => match e with
      | .app f x => do
        let a ← verify g Γ f pf
        let b ← verify g Γ x px
        match a with | .arr p q => if p=b then some q else none | _ => none
      | _ => none
  | .gen pr => match e with
      | .gen j b => if OperatorCertificate.valueForm (OperatorCertificate.source b) then
          (verify g (Γ.map (rename (bump j))) b pr).map (.all j) else none
      | _ => none
  | .spec pr norm => match e with
      | .spec j x b => do
        let a ← verify g Γ b pr
        match a with
        | .all k body => if k=j ∧ j≤g then TypeNormalizationCertificate.check j 0 x body norm else none
        | _ => none
      | _ => none

/-- All accepted bounded verifications agree with the independent source
type checker. In particular they cannot accept a false specialization. -/
theorem sound (p : Evidence) {e : Cert} {g Γ a} (h : verify g Γ e p = some a) :
    OperatorCertificate.infer g Γ e = some a := by
  induction p generalizing e Γ a with
  | var => cases e <;> simp_all [verify,OperatorCertificate.infer]
  | draw => cases e <;> simp_all [verify,OperatorCertificate.infer]
  | lam p ih =>
    cases e <;> simp [verify] at h
    rename_i t b
    cases e1 : verify g (t::Γ) b p with
    | none => simp [e1] at h
    | some w =>
      simp [e1] at h; subst a
      simp [OperatorCertificate.infer,ih e1]
  | app pf px ihf ihx =>
    cases e <;> simp [verify] at h
    rename_i f x
    cases ef : verify g Γ f pf with
    | none => simp [ef] at h
    | some tf =>
      cases ex : verify g Γ x px with
      | none => simp [ef,ex] at h
      | some tx =>
        cases tf <;> simp [ef,ex] at h
        rename_i a₀ b₀
        obtain ⟨he,rfl⟩ := h
        simp [OperatorCertificate.infer,ihf ef,ihx ex,he]
  | gen p ih =>
    cases e <;> simp [verify] at h
    rename_i j b
    obtain ⟨hv,w,ee,rfl⟩ := h
    simp [OperatorCertificate.infer,hv,ih ee]
  | spec p cert ih =>
    cases e <;> simp [verify] at h
    rename_i j x b
    cases ee : verify g Γ b p with
    | none => simp [ee] at h
    | some w =>
      cases w <;> simp [ee] at h
      rename_i k body
      obtain ⟨⟨rfl,hg⟩,hc⟩ := h
      have hv := TypeNormalizationCertificate.sound cert hc
      simp [OperatorCertificate.infer,ih ee,hg,hv]

/-- Produce bounded evidence from the actual existing typed derivation.
Only the producer invokes the unbounded type normalization routine. -/
def extract {g Γ m a} (d : CBV g Γ m a) : Evidence :=
  match d with
  | .var _ => .var
  | .draw => .draw
  | .lam b => .lam (extract b)
  | .app f x => .app (extract f) (extract x)
  | .gen _ b => .gen (extract b)
  | .spec (j := j) (a := body) x _ b => .spec (extract b) (certificate j 0 x body)

theorem extractCorrect {g Γ m a} (d : CBV g Γ m a) :
    verify g Γ (OperatorCertificate.extract d) (extract d) = some a := by
  induction d with
  | var h => exact h
  | draw => rfl
  | lam _ ih => simp [extract,verify,OperatorCertificate.extract,ih]
  | app _ _ ihf ihx => simp [extract,verify,OperatorCertificate.extract,ihf,ihx]
  | gen hv b ih => simp [extract,verify,OperatorCertificate.extract,OperatorCertificate.extractSource,
      (OperatorCertificate.valueFormIff _).mpr hv,ih]
  | spec x hg b ih => simp [extract,verify,OperatorCertificate.extract,ih,hg,
      TypeNormalizationCertificate.certificateCorrect]


/-- Decorate an independent operator term with a normalization tree at
each specialization. Only this producer calls unbounded `infer`. -/
def decorate (g : Nat) (Γ : List Ty) : Cert → Evidence
  | .var _ => .var
  | .draw => .draw
  | .lam a b => .lam (decorate g (a::Γ) b)
  | .app f x => .app (decorate g Γ f) (decorate g Γ x)
  | .gen j b => .gen (decorate g (Γ.map (rename (bump j))) b)
  | .spec j x b => .spec (decorate g Γ b)
      (match OperatorCertificate.infer g Γ b with
       | some (.all _ body) => certificate j 0 x body
       | _ => .ground)

theorem decorateCorrect (e : Cert) {g Γ a} (h : OperatorCertificate.infer g Γ e = some a) :
    verify g Γ e (decorate g Γ e) = some a := by
  induction e generalizing Γ a with
  | var => exact h
  | draw => exact h
  | lam t b ih =>
    simp only [OperatorCertificate.infer] at h
    cases eb : OperatorCertificate.infer g (t::Γ) b with
    | none => simp [eb] at h
    | some w =>
      simp [eb] at h; subst a
      simp [decorate,verify,ih eb]
  | app f x ihf ihx =>
    simp only [OperatorCertificate.infer] at h
    cases ef : OperatorCertificate.infer g Γ f with
    | none => simp [ef] at h
    | some tf =>
      cases ex : OperatorCertificate.infer g Γ x with
      | none => simp [ef,ex] at h
      | some tx =>
        cases tf <;> simp [ef,ex] at h
        rename_i p q
        obtain ⟨he,rfl⟩ := h
        simp [decorate,verify,ihf ef,ihx ex,he]
  | gen j b ih =>
    simp [OperatorCertificate.infer] at h
    obtain ⟨hv,w,eb,rfl⟩ := h
    simp [decorate,verify,hv,ih eb]
  | spec j x b ih =>
    simp only [OperatorCertificate.infer] at h
    cases eb : OperatorCertificate.infer g Γ b with
    | none => simp [eb] at h
    | some w =>
      cases w <;> simp [eb] at h
      rename_i k body
      obtain ⟨⟨rfl,hg⟩,rfl⟩ := h
      simp [decorate,verify,ih eb,eb,hg,TypeNormalizationCertificate.certificateCorrect]

/-- Any successful type evidence equals the unique canonical decoration.
No duplicate notation points are introduced by carrying these traces. -/
theorem exactDecoration (p : Evidence) {e : Cert} {g Γ a}
    (h : verify g Γ e p = some a) : p = decorate g Γ e := by
  induction p generalizing e Γ a with
  | var => cases e <;> simp_all [verify,decorate]
  | draw => cases e <;> simp_all [verify,decorate]
  | lam p ih =>
    cases e <;> simp [verify] at h
    rename_i t b
    obtain ⟨w,hw,_⟩ := h
    simp [decorate,ih hw]
  | app pf px ihf ihx =>
    cases e <;> simp [verify] at h
    rename_i f x
    cases ef : verify g Γ f pf with
    | none => simp [ef] at h
    | some tf =>
      cases ex : verify g Γ x px with
      | none => simp [ef,ex] at h
      | some tx => simp [decorate,ihf ef,ihx ex]
  | gen p ih =>
    cases e <;> simp [verify] at h
    rename_i j b
    obtain ⟨hv,w,eb,_⟩ := h
    simp [decorate,ih eb]
  | spec p cert ih =>
    cases e <;> simp [verify] at h
    rename_i j x b
    cases ee : verify g Γ b p with
    | none => simp [ee] at h
    | some w =>
      cases w <;> simp [ee] at h
      rename_i k body
      obtain ⟨⟨rfl,hg⟩,hc⟩ := h
      have hcert := TypeNormalizationCertificate.unique hc (TypeNormalizationCertificate.certificateCorrect k 0 x body)
      simp [decorate,ih ee,sound p ee,hcert]

/-- The optional decorated verifier has the same accepted operators as
the original independently typed grammar. -/
def admitted (g s : Nat) (e : Cert) (p : Evidence) : Bool :=
    decide (OperatorCertificate.costSize e≤s ∧ OperatorCertificate.actualGrade e≤g) &&
    (verify g [] e p).isSome

theorem admittedSound {g s : Nat} {e : Cert} {p : Evidence}
    (h : admitted g s e p = true) : OperatorCertificate.admitted g s e = true := by
  simp only [admitted,OperatorCertificate.admitted,Bool.and_eq_true] at h ⊢
  refine ⟨h.1,?_⟩
  cases ee : verify g [] e p with
  | none => simp [ee] at h
  | some w => simp [sound p ee]

theorem admittedComplete {g s : Nat} {e : Cert}
    (h : OperatorCertificate.admitted g s e = true) : admitted g s e (decorate g [] e) = true := by
  simp only [admitted,OperatorCertificate.admitted,Bool.and_eq_true] at h ⊢
  refine ⟨h.1,?_⟩
  cases ee : OperatorCertificate.infer g [] e with
  | none => simp [ee] at h
  | some w => simp [decorateCorrect e ee]

#print axioms decorateCorrect
#print axioms exactDecoration
#print axioms admittedSound
#print axioms admittedComplete
#print axioms sound
#print axioms extractCorrect
end FiniteTrace.CertifiedOperator
