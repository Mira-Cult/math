import ApertureDiagramWireOps

/-! Reduction of the actual transition to the local digit table, including the terminal and blocked cases. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

def step (d : Nat) (x k i : Q B) := ifZero k 0 (dispatch d x (tail k) (head k) i)

theorem transition (d : Nat) (x k i : Q B) :
    two (Code.transition d).code (encode x k) i = step d x k i := by
  change two (Code.transitionCode d) (encode x k) i = _
  rw [two,Code.transitionCode,evOne,evPair,evProj,evProj,slot0,slot1,Code.machine]
  simp only [ap_zero,ap_const,ap_dispatch,ap_left,ap_right,ap_hd,ap_tl,evProj1,
    first_pair,second_pair,num_zero,step]

def Pays (P : Q B → Q B → Prop) (z : Q B) :=
  ∀ x k, z=ret x k → P x k

structure Closed (P : Q B → Q B → Prop) (d : Nat) : Prop where
  run : ∀ x k, (∀ i, Pays P (step d x k i)) → P x k

variable {P : Q B → Q B → Prop} {x k i y l : Q B} {d : Nat}

theorem pays_ret (u : P x k) : Pays P (ret x k) := by
  intro y l h
  obtain ⟨rfl,rfl⟩ := encode_inj (S_inj.mp h)
  exact u

theorem Closed.done (h : Closed P d) (x : Q B) : P x 0 := by
  apply h.run
  intro i y l e
  rw [step,ifZero,ite_eq_left rfl] at e
  exact (S_ne_zero _ e.symm).elim

theorem Closed.block (h : Closed P d) : Pays P (numeral B 1) := by
  have e : numeral B 1 = ret 0 0 := by simp [ret,encode,numeral]
  rw [e]; exact pays_ret (h.done _)

theorem Closed.operation (h : Closed P d) {t : Nat} {u : Q B}
    (ok : ∀ i, Pays P (dispatch d x k (encode (numeral B t) u) i)) :
    P x (put t u k) := by
  apply h.run
  intro i
  rw [step,put,ifZero,ite_eq_right (push_ne _ _),head_push,tail_push]
  exact ok i

end
end Aperture.Names.Mixed.Numerics.Machine
