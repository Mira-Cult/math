import ArithmeticHenkin.DefinableSoundness
import L2Logic.FinitePi11Tests
set_option autoImplicit false
namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2
open L2Logic.Pi11CA0.Tests
universe u
variable {M : Type u} (A : Arithmetic M) {P Q : M→Prop}

def tagValue (A : Arithmetic M) (count k : Nat) (v : M) : M :=
  termEval A (fun _=>v) (tag count k (.var 0))

theorem numEnvAgree (k : Nat) (a b : Nat→M) :
    termEval A a (.num k)=termEval A b (.num k) := by
  induction k with
  | zero=>rfl
  | succ k ih=>change A.succ (termEval A a (.num k))=A.succ (termEval A b (.num k));rw [ih]

theorem tagValueRead (count k x : Nat) (a : Nat→M) :
    termEval A a (tag count k (.var x))=tagValue A count k (a x) := by
  unfold tagValue tag
  simp only [termEval]
  rw [numEnvAgree A (count+1) a (fun _=>a x),numEnvAgree A k a (fun _=>a x)]

/-- The finite conjunction of the original arithmetic tag clauses is
read at all model numbers. The count and clause position are fixed
external naturals; no disjointness of residues is assumed. -/
theorem clausesRead (count x z k : Nat) (hx : x≠z) (ps : List Form)
    (a : NEnv M) (s : SEnv A P Q) :
    holds A (clauses count x (.var z) k ps) a s ↔
      ∀ (j : Nat) (hj : j<ps.length),∀ v : M,a z=tagValue A count (k+j) v→holds A ps[j] (upd a x v) s := by
  induction ps generalizing k with
  | nil => simp [clauses,holds,termEval]
  | cons p ps ih =>
    have hhead : holds A (clause count x (.var z) k p) a s ↔
        ∀ v : M,a z=tagValue A count k v→holds A p (upd a x v) s := by
      unfold clause
      simp only [holds]
      apply forall_congr'
      intro v
      rw [tagValueRead]
      simp [termEval,upd,hx.symm]
    rw [clauses,holdAnd,hhead,ih]
    constructor
    · rintro ⟨h0,hr⟩ j hj v hv
      cases j with
      | zero =>
        exact h0 v hv
      | succ j =>
        have hj' : j<ps.length := by simpa using hj
        exact hr j hj' v (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hv)
    · intro h
      refine ⟨?_,?_⟩
      · intro v hv
        exact h 0 (by simp) v (by simpa only [Nat.add_zero] using hv)
      · intro j hj v hv
        exact h (j+1) (by simpa using Nat.succ_lt_succ hj) v
          (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hv)

theorem layerSetupRead (l : Layer) (a : NEnv M) (S : SEnv A P Q) :
    holds A l.setup a S ↔
    ∀ w : M,(S l.J).val w ↔ ∀ Y : DSet A P Q,
      (∀ v : M,w=tagValue A (l.ps.length+1) 0 v→(S l.I).val v) ∧
      (∀ (j : Nat) (hj : j<l.ps.length),∀ v : M,w=tagValue A (l.ps.length+1) (j+1) v→
        holds A l.ps[j] (upd (upd a l.z w) l.x v) (upd S l.U Y)) := by
  unfold Layer.setup definition
  rw [holds]
  apply forall_congr'
  intro w
  rw [holdIff]
  simp only [holds,termEval,upd]
  apply iff_congr Iff.rfl
  apply forall_congr'
  intro Y
  rw [clausesRead A _ _ _ _ l.xz]
  simp only [upd,List.length_cons,Nat.zero_add]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro v hv
      have h0 := h 0 (Nat.zero_lt_succ _) v hv
      simpa [holds,termEval,upd,l.ui.symm] using h0
    · intro j hj v hv
      exact h (j+1) (by omega) v hv
  · rintro ⟨h0,hr⟩ j hj v hv
    cases j with
    | zero =>
      have h := h0 v hv
      simpa [holds,termEval,upd,l.ui.symm] using h
    | succ j =>exact hr j (by omega) v hv

#print axioms layerSetupRead
end L2Logic.ACA0.DefinableSets
