import ParameterFreeReadersCoding.TaggedRowBasics
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open PRSource (GraphParity graphFunctional)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp allElim impElim allIntro impIntro weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def taggedMemberIntro (parity : GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (level i : Nat) (v z : NTerm) :
    Derives B truth [.row level z true,tagGraph i v z] (taggedMember level i v) := by
  unfold taggedMember
  apply allIntro
  apply impIntro
  let V:=v.rename Nat.succ
  let Z:=z.rename Nat.succ
  let G0:=tagGraph i V (.var 0)
  let G1:=tagGraph i V Z
  let Γ:=[G0,.row level Z true,G1]
  change Derives B truth Γ (.row level (.var 0) true)
  have h : Derives B truth Γ (.arith eq [Z,.var 0] true) := by
    apply useSequent [G1,G0] (graphFunctional parity eq hEq tagPairPR [.num i,V] rfl Z (.var 0))
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    by_cases he:a=G1
    · subst a; exact hyp (by simp [Γ])
    · have e:=ha.resolve_left he
      subst a; exact hyp (by simp [Γ])
  have d := StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq (.row level (.var 0) true) Z (.var 0)
  apply useSequent [.row level Z true,.arith eq [Z,.var 0] true]
    (StandardProof.weaken (Γ:=[.row level Z false,.row level (.var 0) true,.arith eq [Z,.var 0] false])
      (by simp [Sequent.Sub,Formula.neg]) (by exact d))
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he:a=.row level Z true
  · subst a; exact hyp (by simp [Γ])
  · have e:=ha.resolve_left he
    subst a; exact h

/-- Guarded component invariant used for full leastness of a grouped
row. The invariant is vacuously true outside its selected tag. -/
def taggedPush (i : Nat) (F : Formula) (z : NTerm) : Formula :=
  .all (ND.imp (tagGraph i (.var 0) (z.rename Nat.succ))
    (F.shiftParams.at (.var 0)))

theorem taggedPushReadback (i : Nat) (F : Formula) (z v : NTerm) :
    (ND.imp (tagGraph i (.var 0) (z.rename Nat.succ)) (F.shiftParams.at (.var 0))).at v =
      ND.imp (tagGraph i v z) (F.at v) := by
  rw [Formula.shiftParams_at_var]
  have h : (z.rename Nat.succ).subst (argSub v)=z := by
    rw [NTerm.rename_subst]
    exact NTerm.subst_var z
  simp only [ND.imp,Formula.at,Formula.subst,Formula.neg_subst,tagGraphSubst,h]
  rfl

def taggedPushRead {Γ : Sequent} (i : Nat) (F : Formula) (z v : NTerm)
    (h : Derives B truth Γ (taggedPush i F z)) (g : Derives B truth Γ (tagGraph i v z)) :
    Derives B truth Γ (F.at v) := by
  have d:=allElim v h
  rw [taggedPushReadback] at d
  exact impElim d g

#print axioms taggedMemberIntro
#print axioms taggedPushRead
end ParameterFreeReaders.Buchholz.ID.Candidates
