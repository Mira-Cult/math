import Mathlib.Computability.RE

/-! The finite-box diagonal used in Article 1 Proposition 7.5.
The proof verifier is a parameter and the soundness hypothesis is the
actual totality of the universally enumerated certified programs.
The coded-model derivation of soundness inside the stronger theory
is separate. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.CertifiedDiagonal
open Denumerable Nat.Partrec.Code
open Nat.Partrec (Code)

structure CertifiedPrograms where
  verify : Nat→Nat→Bool
  verifyPR : Primrec₂ verify
  sound : ∀ e p, verify e p=true → ∀ x, (eval (ofNat Code e) x).Dom

def guarded (C : CertifiedPrograms) (x e p : Nat) : Part Nat :=
  bif C.verify e p then eval (ofNat Code e) x else Part.some 0

theorem guardedTotal (C : CertifiedPrograms) (x e p : Nat) : (guarded C x e p).Dom := by
  unfold guarded
  cases h : C.verify e p
  · trivial
  · exact C.sound e p h x

noncomputable def candidate (C : CertifiedPrograms) (x e p : Nat) : Nat :=
  (guarded C x e p).get (guardedTotal C x e p)

theorem guardedPartrec (C : CertifiedPrograms) : Partrec (fun t : Nat × Nat × Nat => guarded C t.1 t.2.1 t.2.2) := by
  unfold guarded
  let test : Computable (fun t : Nat × Nat × Nat => C.verify t.2.1 t.2.2) := C.verifyPR.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  let code : Computable (fun t : Nat × Nat × Nat => ofNat Code t.2.1) := (Primrec.ofNat Code).to_comp.comp (Computable.fst.comp Computable.snd)
  exact Partrec.cond test (eval_part.comp code Computable.fst)
    ((Computable.const (0:Nat) : Computable (fun _ : Nat × Nat × Nat => 0)).partrec)

theorem candidateComputable (C : CertifiedPrograms) : Computable (fun t : Nat × Nat × Nat => candidate C t.1 t.2.1 t.2.2) := by
  apply Partrec.of_eq_tot (guardedPartrec C)
  rintro ⟨x,e,p⟩
  exact ⟨guardedTotal C x e p,rfl⟩

theorem candidateCorrect (C : CertifiedPrograms) (e p x y : Nat) (ok : C.verify e p=true)
    (out : y ∈ eval (ofNat Code e) x) : candidate C x e p=y := by
  have hmem : candidate C x e p ∈ guarded C x e p := Part.get_mem _
  have ex : guarded C x e p=eval (ofNat Code e) x := by simp [guarded,ok]
  rw [ex] at hmem
  exact Part.mem_unique hmem out

/-- Single numerical enumeration of the same finite square box; all
outside-square pair codes contribute zero. -/
def boundedF (f : Nat→Nat→Nat→Nat) (x q : Nat) : Nat :=
  bif ((Nat.unpair q).1≤x && (Nat.unpair q).2≤x) then f x (Nat.unpair q).1 (Nat.unpair q).2 else 0

theorem boundedFComputable (f : Nat→Nat→Nat→Nat) (cf : Computable (fun t : Nat × Nat × Nat => f t.1 t.2.1 t.2.2)) : Computable₂ (boundedF f) := by
  unfold Computable₂ boundedF
  let e : Primrec (fun t : Nat × Nat => (Nat.unpair t.2).1) := Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  let p : Primrec (fun t : Nat × Nat => (Nat.unpair t.2).2) := Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  let inside : Primrec (fun t : Nat × Nat => (decide ((Nat.unpair t.2).1≤t.1) && decide ((Nat.unpair t.2).2≤t.1))) :=
    Primrec.and.comp (Primrec.nat_le.decide.comp e Primrec.fst) (Primrec.nat_le.decide.comp p Primrec.fst)
  have val : Computable (fun t : Nat × Nat => f t.1 (Nat.unpair t.2).1 (Nat.unpair t.2).2) :=
    cf.comp (Computable.fst.pair (e.to_comp.pair p.to_comp))
  exact Computable.cond inside.to_comp val (Computable.const 0)

noncomputable def boundedCandidate (C : CertifiedPrograms) := boundedF (candidate C)

theorem boundedCandidateComputable (C : CertifiedPrograms) : Computable₂ (boundedCandidate C) :=
  boundedFComputable _ (candidateComputable C)

def prefixMax (f : Nat→Nat→Nat) (x : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => max (prefixMax f x n) (f x n)

theorem prefixMaxComputable (f : Nat→Nat→Nat) (cf : Computable₂ f) : Computable₂ (prefixMax f) := by
  let step : Computable₂ (fun (x : Nat) (q : Nat × Nat) => max q.2 (f x q.1)) :=
    Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (cf.comp Computable.fst (Computable.fst.comp Computable.snd))
  have runRec : Computable (fun t : Nat × Nat => Nat.rec (motive := fun _ => Nat) 0 (fun n a => max a (f t.1 n)) t.2) :=
    Computable.nat_rec (Computable.snd : Computable (Prod.snd : Nat × Nat→Nat)) (Computable.const 0)
      (step.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂
  apply runRec.of_eq
  rintro ⟨x,n⟩
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun a => max a (f x n)) ih

def boxSize (x : Nat) : Nat := (x+1)*(x+1)
noncomputable def diagonal (C : CertifiedPrograms) (x : Nat) : Nat := prefixMax (boundedCandidate C) x (boxSize x)+1

theorem diagonalComputable (C : CertifiedPrograms) : Computable (diagonal C) :=
  Primrec.succ.to_comp.comp ((prefixMaxComputable _ (boundedCandidateComputable C)).comp Computable.id
    (Primrec.nat_mul.comp Primrec.succ Primrec.succ).to_comp)

theorem prefixMaxBound (f : Nat→Nat→Nat) (x q N : Nat) (lt : q<N) : f x q≤prefixMax f x N := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases eq : q=N
    · subst q; exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

theorem strictDomination (C : CertifiedPrograms) (e p : Nat) (ok : C.verify e p=true) :
    ∀ x≥max e p, ∀ y ∈ eval (ofNat Code e) x, y<diagonal C x := by
  intro x hx y hy
  have lt : Nat.pair e p<boxSize x := by
    have h := Nat.pair_lt_max_add_one_sq e p
    rw [pow_two] at h
    exact h.trans_le (Nat.mul_le_mul (by omega) (by omega))
  have a := prefixMaxBound (boundedCandidate C) x (Nat.pair e p) (boxSize x) lt
  have ep : e≤x := (le_max_left _ _).trans hx
  have pp : p≤x := (le_max_right _ _).trans hx
  have same : boundedCandidate C x (Nat.pair e p)=candidate C x e p := by simp [boundedCandidate,boundedF,ep,pp]
  rw [same,candidateCorrect C e p x y ok hy] at a
  exact Nat.lt_succ_of_le a

theorem diagonalNotCertified (C : CertifiedPrograms) :
    ¬ ∃ e p, C.verify e p=true ∧ ∀ x, diagonal C x ∈ eval (ofNat Code e) x := by
  rintro ⟨e,p,ok,h⟩
  let x := max e p
  exact (Nat.lt_irrefl (diagonal C x)) (strictDomination C e p ok x (Nat.le_refl _) _ (h x))

#print axioms candidateCorrect
#print axioms diagonalComputable
#print axioms strictDomination
#print axioms diagonalNotCertified
end OrdinalProperties.CertifiedDiagonal
