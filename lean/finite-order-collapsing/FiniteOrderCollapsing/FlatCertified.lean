import FiniteOrderCollapsing.FlatBH
import FiniteOrderCollapsing.Certified.CertifiedStagedTrace
/-! Primitive-recursive certificate presentation of the single BH syntax.
Certificate evidence is unique and does not participate in comparison. -/
namespace FlatBH.Certified
open CertifiedStagedTrace (CertifiedLabel canonical)

def spec : StagedBH.TraceSpec CertifiedLabel := ⟨
  fun g _ a n => CertifiedStagedTrace.legal g (FlatBH.weight a.raw) a n,
  fun a b cross => FlatBH.traceCmp a.raw b.raw cross⟩

abbrev Term := StagedBH.Term CertifiedLabel

def valid (g : Nat) (a : Term) : Bool := (a.stage == 0) && StagedBH.legal spec g a

def compare := StagedBH.compare spec

def erase := CertifiedStagedTrace.eraseTerm

def decorate := CertifiedStagedTrace.decorateTerm

theorem compareErase (a b : Term) : FlatBH.compare (erase a) (erase b) = compare a b :=
  StagedBH.compareMap spec FlatBH.spec CertifiedLabel.raw (fun _ _ _ => rfl) a b

theorem compareDecorate (a b : FlatBH.Term) : compare (decorate a) (decorate b) = FlatBH.compare a b :=
  StagedBH.compareMap FlatBH.spec spec canonical (fun _ _ _ => rfl) a b

theorem eraseLegal {g : Nat} {a : Term} (h : valid g a = true) : FlatBH.valid g (erase a) = true := by
  simp only [valid,FlatBH.valid,SingleBH.Config.valid,Bool.and_eq_true] at h ⊢
  refine ⟨?_,?_⟩
  · simpa [erase,CertifiedStagedTrace.eraseTerm] using h.1
  · exact StagedBH.legalMap spec FlatBH.spec CertifiedLabel.raw (fun _ _ _ => rfl)
      (fun _ _ _ _ he => CertifiedStagedTrace.forgetLegal he) a g h.2

theorem decorateLegal {g : Nat} {a : FlatBH.Term} (h : FlatBH.valid g a = true) : valid g (decorate a) = true := by
  simp only [valid,FlatBH.valid,SingleBH.Config.valid,Bool.and_eq_true] at h ⊢
  refine ⟨?_,?_⟩
  · simpa [decorate,CertifiedStagedTrace.decorateTerm] using h.1
  · exact StagedBH.legalMap FlatBH.spec spec canonical (fun _ _ _ => rfl)
      (fun _ _ _ _ he => CertifiedStagedTrace.canonicalLegal he) a g h.2

theorem eraseDecorate (a : FlatBH.Term) : erase (decorate a) = a := CertifiedStagedTrace.eraseDecorate a

private theorem mapSelf (f : Term → Term) (xs : List Term) (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons]; rw [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem decorateErase {g : Nat} {a : Term} (h : valid g a = true) : decorate (erase a) = a := by
  have aux : ∀ k a, a.size ≤ k → StagedBH.legal spec g a = true → decorate (erase a) = a := by
    intro k
    induction k with
    | zero => intro a ha _; have hp := StagedBH.Term.sizePos a; omega
    | succ n ih =>
      intro a hsize hl
      cases a with
      | omega s i => rfl
      | psi s t xs =>
        have hh := hl
        rw [StagedBH.psiLegalEquation] at hh
        simp only [Bool.and_eq_true] at hh
        have ht : canonical t.raw = t := (CertifiedStagedTrace.exactCanonical hh.1.1).symm
        simp only [decorate,erase,CertifiedStagedTrace.eraseTerm,CertifiedStagedTrace.decorateTerm,StagedBH.mapPsi,List.map_map,ht]
        congr 1
        apply mapSelf
        intro x hx
        have sm := StagedBH.Term.supportSmaller (.psi s t xs) x hx
        exact ih x (by omega) (StagedBH.supportLegal spec hl hx)
  have hh := h
  simp only [valid,Bool.and_eq_true] at hh
  exact aux _ a (Nat.le_refl _) hh.2

#print axioms compareErase
#print axioms compareDecorate
#print axioms eraseLegal
#print axioms decorateLegal
#print axioms eraseDecorate
#print axioms decorateErase
end FlatBH.Certified
