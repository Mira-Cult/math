import FiniteOrderAnalysis.Internal.AperturePaneModelWire

/-! Unpacked width-register transition at arbitrary diagram inputs.
The result is zero only if there was no step. -/
namespace Aperture.Names.Mixed.Numerics.Pane.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.BasalColours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical

open Aperture.Names.Mixed.Numerics.BasalColours (val model)

def step (g : Nat) (d x k i : Q B) := ifZero k 0 (dispatch g d x (tail k) (head k) i)

def carry (d z : Q B) := ifZero z 0 (S (encode d (one Code.pred z)))

theorem transition (g : Nat) (d x k i : Q B) :
    two (Graded.Wide.kernel g) (encode d (encode x k)) i = carry d (step g d x k i) := by
  rw [two,Graded.Wide.kernel,evOne,evPair,evProj,evProj,slot0,slot1]
  simp only [Graded.Wide.carry,Graded.Wide.machine,ap_zero,ap_const,ap_dispatch,
    ap_left,ap_right,ap_hd,ap_tl,ap_inc,ap_one,ap_pair,evProj1,
    first_pair,second_pair,num_zero,step,carry]

@[simp] theorem carryZero (d : Q B) : carry d 0 = 0 := by simp [carry,ifZero]

@[simp] theorem carrySucc (d s : Q B) : carry d (S s) = S (encode d s) := by simp [carry,ifZero,S_ne_zero]

def next (M : Henkin (vmax+3)) (d x k y l : NumTm) :=
  ∃ i : Q (BasalColours.model M), step (vmax) (BasalColours.val M d) (BasalColours.val M x) (BasalColours.val M k) i =
    S (encode (BasalColours.val M y) (BasalColours.val M l))

def Pays (P : Q B → Q B → Prop) (z : Q B) :=
  ∀ x k, z=ret x k → P x k

structure Closed (P : Q B → Q B → Prop) (g : Nat) (d : Q B) : Prop where
  run : ∀ x k, (∀ i, Pays P (step g d x k i)) → P x k

variable {P : Q B → Q B → Prop} {x k i y l : Q B} {g : Nat} {d : Q B}

theorem pays_ret (u : P x k) : Pays P (ret x k) := by
  intro y l h
  obtain ⟨rfl,rfl⟩ := encode_inj (S_inj.mp h)
  exact u

theorem Closed.done (h : Closed P g d) (x : Q B) : P x 0 := by
  apply h.run
  intro i y l e
  rw [step,ifZero,ite_eq_left rfl] at e
  exact (S_ne_zero _ e.symm).elim

theorem Closed.block (h : Closed P g d) : Pays P (numeral B 1) := by
  have e : numeral B 1 = ret 0 0 := by simp [ret,encode,numeral]
  rw [e]; exact pays_ret (h.done _)

theorem Closed.operation (h : Closed P g d) {t : Nat} {u : Q B}
    (ok : ∀ i, Pays P (dispatch g d x k (encode (numeral B t) u) i)) :
    P x (put t u k) := by
  apply h.run
  intro i
  rw [step,put,ifZero,ite_eq_right (push_ne _ _),head_push,tail_push]
  exact ok i

end
end Aperture.Names.Mixed.Numerics.Pane.Machine
