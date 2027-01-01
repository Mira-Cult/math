import PRALogic.CertificateBuilder
import PRALogic.Soundness

/-!
# Discharging a finite PRA context

Search terms · deduction theorem | implicational closure | context discharge |
certificate compilation

The first hypothesis is discharged first and therefore becomes the innermost
implication. No permutation, freshness or normalization of the input is needed.
-/

set_option autoImplicit false
namespace Aperture.PRA.Object.Certificates

def chain : List Fm → Fm → Fm
  | [], q => q
  | p :: ps, q => chain ps (.imp p q)

def discharge (j : Judgment) : Judgment := ⟨[],chain j.context j.conclusion⟩

def closeProof : List Fm → Fm → Proof → Proof
  | [], _, d => d
  | p :: ps, q, d => closeProof ps (.imp p q)
      (.node (.impI ps p q) (fun _ => d))

theorem accepted_close {Γ : List Fm} {q : Fm} {d : Proof}
    (h : Accepted d ⟨Γ,q⟩) : Accepted (closeProof Γ q d) ⟨[],chain Γ q⟩ := by
  induction Γ generalizing q d with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    apply Accepted.node (.impI ps p q) _ rfl
    intro i
    exact Fin.cases h (fun j => Fin.elim0 j) i

theorem chain_iff {M : Type} [Ops M] (ν : Nat → M) (Γ : List Fm) (q : Fm) :
    (chain Γ q).holds ν ↔ (Assume ν Γ → q.holds ν) := by
  induction Γ generalizing q with
  | nil => exact ⟨fun h _ => h, fun h => h (fun _ e => False.elim (List.not_mem_nil e))⟩
  | cons p ps ih =>
    rw [chain,ih,Fm.holds]
    exact ⟨fun h a => h (fun t e => a t (List.mem_cons_of_mem _ e)) (a p (List.mem_cons_self ..)),
      fun h a t => h (a.more t)⟩

/-- Independently usable finite certificates of every projection out of
a finite context, including non-leading and repeated hypotheses. -/
def projection (Γ : List Fm) (i : Fin Γ.length) :
    Checked (discharge ⟨Γ,Γ.get i⟩) :=
  let d := Checked.hyp Γ (Γ.get i) (List.get_mem Γ i)
  ⟨_,accepted_close d.accepted⟩

end Aperture.PRA.Object.Certificates
