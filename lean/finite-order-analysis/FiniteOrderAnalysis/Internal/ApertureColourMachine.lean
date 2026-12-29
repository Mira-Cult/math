import FiniteOrderAnalysis.Internal.ApertureColourWireOps

/-! Reduction of the actual transition to the local digit table, including the terminal and blocked cases. -/
namespace Aperture.Names.Mixed.Numerics.SharedColours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

def step (g d : Nat) (x k i : Q B) := ifZero k 0 (dispatch g d x (tail k) (head k) i)

theorem transition (g d : Nat) (x k i : Q B) :
    two (Graded.Code.transitionCode g d) (encode x k) i = step g d x k i := by
  change two (Graded.Code.transitionCode g d) (encode x k) i = _
  rw [two,Graded.Code.transitionCode,evOne,evPair,evProj,evProj,slot0,slot1,Graded.Code.machine]
  simp only [ap_zero,ap_const,ap_dispatch,ap_left,ap_right,ap_hd,ap_tl,evProj1,
    first_pair,second_pair,num_zero,step]

def Pays (P : Q B → Q B → Prop) (z : Q B) :=
  ∀ x k, z=ret x k → P x k

variable {P : Q B → Q B → Prop} {x k i y l : Q B} {g d : Nat}

theorem pays_ret (u : P x k) : Pays P (ret x k) := by
  intro y l h
  obtain ⟨rfl,rfl⟩ := encode_inj (S_inj.mp h)
  exact u

end
end Aperture.Names.Mixed.Numerics.SharedColours.Machine
