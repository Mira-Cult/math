import FiniteOrderCollapsing.Structural.StagedOperatorBound
import FiniteOrderCollapsing.Certified.CertifiedOperator
import CollapsingOrdinals.TraceDecoration
/-! A certificate-decorated legality presentation of the *same* staged
collapse notation. The new verifier never calls hereditary `inst`.
Erasing the unique type-check evidence preserves and reflects the term
order and legality; there are no duplicate ordinal positions. -/
namespace CertifiedStagedTrace
open FiniteTrace
open StagedOperatorBound (Label operator)

structure CertifiedLabel where
  raw : Label
  evidence : CertifiedOperator.Evidence
  deriving Repr, DecidableEq

def canonical (a : Label) : CertifiedLabel :=
  ⟨a,CertifiedOperator.decorate (OperatorCertificate.actualGrade (operator a)) [] (operator a)⟩

def legal (g s : Nat) (a : CertifiedLabel) (n : Nat) : Bool :=
  CertifiedOperator.admitted (min g s) s (operator a.raw) a.evidence &&
    match a.raw with
    | .position t => StructuralTrace.checked n (StructuralMajorant.assign (OperatorCertificate.source t.operator)) t.path && StructuralTrace.covers n t.path
    | .endpoint _ => n == 0

def spec : StagedBH.TraceSpec CertifiedLabel where
  legal := legal
  cmp a b cross := StagedOperatorBound.cmp a.raw b.raw cross

/-- Decorations are independent of the convenience grade whenever both
grades admit all actual specializations. -/
theorem decorateStable (e : OperatorCertificate.Cert) (g h : Nat) {Γ : List Aperture.Tier.Ty}
    (hg : OperatorCertificate.actualGrade e ≤ g) (hh : OperatorCertificate.actualGrade e ≤ h) :
    CertifiedOperator.decorate g Γ e = CertifiedOperator.decorate h Γ e := by
  induction e generalizing Γ with
  | var | draw => rfl
  | lam a b ih => simpa [CertifiedOperator.decorate] using congrArg CertifiedOperator.Evidence.lam (ih hg hh)
  | app f x ihf ihx =>
    simp only [OperatorCertificate.actualGrade] at hg hh
    simp [CertifiedOperator.decorate,ihf (Nat.max_le.mp hg).1 (Nat.max_le.mp hh).1,
      ihx (Nat.max_le.mp hg).2 (Nat.max_le.mp hh).2]
  | gen j b ih => simpa [CertifiedOperator.decorate] using congrArg CertifiedOperator.Evidence.gen (ih hg hh)
  | spec j x b ih =>
    have hb := (Nat.max_le.mp hg).2
    have hb' := (Nat.max_le.mp hh).2
    simp [CertifiedOperator.decorate,ih hb hb',OperatorCertificate.gradeStable b g h hb hb']

private theorem evidenceCanonical {e : OperatorCertificate.Cert} {g s : Nat} {p : CertifiedOperator.Evidence}
    (h : CertifiedOperator.admitted g s e p = true) :
    p=CertifiedOperator.decorate (OperatorCertificate.actualGrade e) [] e := by
  simp only [CertifiedOperator.admitted,Bool.and_eq_true,decide_eq_true_eq] at h
  cases ee : CertifiedOperator.verify g [] e p with
  | none => simp [ee] at h
  | some w =>
    rw [CertifiedOperator.exactDecoration p ee,decorateStable e g (OperatorCertificate.actualGrade e) h.1.2 (Nat.le_refl _)]

private theorem canonicalAdmitted {e : OperatorCertificate.Cert} {g s : Nat}
    (h : OperatorCertificate.admitted g s e = true) :
    CertifiedOperator.admitted g s e (CertifiedOperator.decorate (OperatorCertificate.actualGrade e) [] e) = true := by
  have hh := h
  simp only [OperatorCertificate.admitted,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hg : OperatorCertificate.actualGrade e≤g := hh.1.2
  rw [← decorateStable e g (OperatorCertificate.actualGrade e) hg (Nat.le_refl _)]
  exact CertifiedOperator.admittedComplete h

theorem forgetLegal {g s : Nat} {a : CertifiedLabel} {n : Nat}
    (h : spec.legal g s a n = true) : StagedOperatorBound.spec.legal g s a.raw n = true := by
  rcases a with ⟨a,p⟩
  cases a with
  | endpoint e =>
    simp only [spec,legal,operator,Bool.and_eq_true] at h
    simp only [StagedOperatorBound.spec,StagedOperatorBound.legal,Bool.and_eq_true]
    exact ⟨CertifiedOperator.admittedSound h.1,h.2⟩
  | position t =>
    simp only [spec,legal,operator,Bool.and_eq_true] at h
    simp only [StagedOperatorBound.spec,StagedOperatorBound.legal,StructuralTrace.legal,Bool.and_eq_true]
    exact ⟨⟨CertifiedOperator.admittedSound h.1,h.2.1⟩,h.2.2⟩

theorem canonicalLegal {g s : Nat} {a : Label} {n : Nat}
    (h : StagedOperatorBound.spec.legal g s a n = true) : spec.legal g s (canonical a) n = true := by
  cases a with
  | endpoint e =>
    simp only [StagedOperatorBound.spec,StagedOperatorBound.legal,Bool.and_eq_true] at h
    simp only [spec,legal,canonical,operator,Bool.and_eq_true]
    exact ⟨canonicalAdmitted h.1,h.2⟩
  | position t =>
    simp only [StagedOperatorBound.spec,StagedOperatorBound.legal,StructuralTrace.legal,Bool.and_eq_true] at h
    simp only [spec,legal,canonical,operator,Bool.and_eq_true]
    exact ⟨canonicalAdmitted h.1.1,h.1.2,h.2⟩

theorem exactCanonical {g s : Nat} {a : CertifiedLabel} {n : Nat}
    (h : spec.legal g s a n = true) : a=canonical a.raw := by
  rcases a with ⟨a,p⟩
  simp only [spec,legal,Bool.and_eq_true] at h
  have he : CertifiedOperator.admitted (min g s) s (operator a) p = true := h.1
  change CertifiedLabel.mk a p = CertifiedLabel.mk a _
  rw [evidenceCanonical he]

/-- Both actual order maps and legality transfer are checked. -/
def eraseTerm (a : StagedBH.Term CertifiedLabel) : StagedBH.Term Label := StagedBH.mapTerm CertifiedLabel.raw a

def decorateTerm (a : StagedBH.Term Label) : StagedBH.Term CertifiedLabel := StagedBH.mapTerm canonical a

theorem compareErase (a b : StagedBH.Term CertifiedLabel) :
    StagedBH.compare StagedOperatorBound.spec (eraseTerm a) (eraseTerm b) = StagedBH.compare spec a b :=
  StagedBH.compareMap spec StagedOperatorBound.spec CertifiedLabel.raw (fun _ _ _ => rfl) a b

theorem compareDecorate (a b : StagedBH.Term Label) :
    StagedBH.compare spec (decorateTerm a) (decorateTerm b) = StagedBH.compare StagedOperatorBound.spec a b :=
  StagedBH.compareMap StagedOperatorBound.spec spec canonical (fun _ _ _ => rfl) a b

theorem eraseLegal {g : Nat} {a : StagedBH.Term CertifiedLabel} (h : StagedBH.legal spec g a = true) :
    StagedBH.legal StagedOperatorBound.spec g (eraseTerm a) = true :=
  StagedBH.legalMap spec StagedOperatorBound.spec CertifiedLabel.raw (fun _ _ _ => rfl)
    (fun _ _ _ _ h => forgetLegal h) a g h

theorem decorateLegal {g : Nat} {a : StagedBH.Term Label} (h : StagedBH.legal StagedOperatorBound.spec g a = true) :
    StagedBH.legal spec g (decorateTerm a) = true :=
  StagedBH.legalMap StagedOperatorBound.spec spec canonical (fun _ _ _ => rfl)
    (fun _ _ _ _ h => canonicalLegal h) a g h

private theorem mapSelf {T : Type} (f : T → T) (xs : List T)
    (h : ∀ x∈xs, f x=x) : xs.map f=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons]; rw [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

/-- Inverse identities. Erasure and canonical decoration are literal code
inverses on legal notation positions, not just non-injective rank maps. -/
theorem eraseDecorate : ∀ a : StagedBH.Term Label, eraseTerm (decorateTerm a)=a := by
  suffices aux : ∀ n (a : StagedBH.Term Label), a.size≤n → eraseTerm (decorateTerm a)=a from
    fun a => aux a.size a (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro a h; have hp:=StagedBH.Term.sizePos a; omega
  | succ n ih =>
    intro a h
    cases a with
    | omega s i => rfl
    | psi s t xs =>
      simp only [eraseTerm,decorateTerm,StagedBH.mapPsi,List.map_map,canonical]
      congr 1
      apply mapSelf
      intro x hx
      exact ih x (by have hs:=StagedBH.Term.supportSmaller (.psi s t xs) x hx; omega)

theorem decorateErase : ∀ a : StagedBH.Term CertifiedLabel, ∀ g,
    StagedBH.legal spec g a=true → decorateTerm (eraseTerm a)=a := by
  suffices aux : ∀ n (a : StagedBH.Term CertifiedLabel), ∀ g,
      a.size≤n → StagedBH.legal spec g a=true → decorateTerm (eraseTerm a)=a from
    fun a g h => aux a.size a g (Nat.le_refl _) h
  intro n
  induction n with
  | zero => intro a g h _; have hp:=StagedBH.Term.sizePos a; omega
  | succ n ih =>
    intro a g h ha
    cases a with
    | omega s i => rfl
    | psi s t xs =>
      have hl:=ha
      rw [StagedBH.psiLegalEquation] at hl
      simp only [Bool.and_eq_true] at hl
      have ht : canonical t.raw=t := (exactCanonical hl.1.1).symm
      simp only [eraseTerm,decorateTerm,StagedBH.mapPsi,List.map_map,ht]
      congr 1
      apply mapSelf
      intro x hx
      exact ih x g (by have hs:=StagedBH.Term.supportSmaller (.psi s t xs) x hx; omega) (StagedBH.supportLegal spec ha hx)

#print axioms forgetLegal
#print axioms exactCanonical
#print axioms compareErase
#print axioms decorateLegal
#print axioms eraseDecorate
#print axioms decorateErase
end CertifiedStagedTrace
