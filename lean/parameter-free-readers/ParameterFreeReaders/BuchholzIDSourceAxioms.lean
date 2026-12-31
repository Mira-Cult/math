import ParameterFreeReaders.BuchholzIDND
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Discharge a finite roster of proved assumptions by ordinary cuts. -/
inductive Roster (B : Bank) (truth : Nat→List Nat→Bool) : Sequent → Type where
  | nil : Roster B truth []
  | cons {p : Formula} {Γ : Sequent} : StandardProof B truth [p] → @Roster B truth Γ → @Roster B truth (p::Γ)

def link {p : Formula} {Γ : Sequent} (r : @Roster B truth Γ) :
    StandardProof B truth (p::Γ.map Formula.neg) → StandardProof B truth [p] :=
  match r with
  | .nil => fun d=>d
  | @Roster.cons _ _ q _ d r => fun h=>link r (by
      apply StandardProof.cut _ q
      · exact .weaken (by simp [Sequent.Sub]) d
      · exact .weaken (by intro f hf; simp only [List.map_cons,List.mem_cons] at hf ⊢; rcases hf with rfl|rfl|e <;> simp_all) h)

def rowClosureInstance (i : Nat) (t : NTerm) (hi : i<B.operators.length) :
    StandardProof B truth [.disj ((B.operator i).at t).neg (.row i t true)] := by
  apply mergeDisj
  exact .closure _ i t hi (.identity _)

def leastInstance (i : Nat) (F : Formula) (t : NTerm) (hi : i<B.operators.length) :
    StandardProof B truth [.disj (.row i t false) (.disj (B.closureFailure i F) (F.at t))] := by
  apply mergeDisj
  apply mergeDisj
  exact .weaken (by simp [Sequent.Sub]) (.least i F t hi)

def inductionInstance (F : Formula) (t : NTerm) :
    StandardProof B truth [.disj (F.at (.num 0)).neg (.disj F.inductionFailure (F.at t))] := by
  apply mergeDisj
  apply mergeDisj
  exact .weaken (by simp [Sequent.Sub]) (.ind F t)
#print axioms link
#print axioms rowClosureInstance
#print axioms leastInstance
#print axioms inductionInstance
end ParameterFreeReaders.Buchholz.ID.ND
