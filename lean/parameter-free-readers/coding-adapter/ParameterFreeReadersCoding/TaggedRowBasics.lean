import ParameterFreeReaders.BuchholzIDSourceRowInterpretation
import ParameterFreeReadersCoding.CandidateRuleComposition
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code
open PRSource (GraphParity graphAtom graphBody graphFunctional graphSymbol)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp allElim impElim allIntro impIntro weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def tagPairPR : PR 2 := pair (.proj 0) (.proj 1)

theorem tagPairExact (i x : Nat) :
    test tagPairPR i x=Aperture.Batch.encode i x := by rw [tagPairPR,test,runPair]; rfl

def tagGraph (i : Nat) (v z : NTerm) : Formula := graphAtom tagPairPR [.num i,v] z

theorem tagGraphRename (i : Nat) (v z : NTerm) (r : Nat→Nat) :
    (tagGraph i v z).rename r=tagGraph i (v.rename r) (z.rename r) := rfl

theorem tagGraphSubst (i : Nat) (v z : NTerm) (σ : Nat→NTerm) :
    (tagGraph i v z).subst σ=tagGraph i (v.subst σ) (z.subst σ) := rfl

theorem tagGraphExact (parity : GraphParity truth) (i : Nat) (v z : NTerm) (e : Nat→Nat) :
    truth (graphSymbol tagPairPR) [z.eval e,i,v.eval e]=true ↔ z.eval e=Aperture.Batch.encode i (v.eval e) := by
  rw [parity tagPairPR (z.eval e) [i,v.eval e] rfl]
  rw [←tagPairExact]
  have h : (fun j : Fin 2=>[i,v.eval e][j.val]?.getD 0)=
      cons i (cons (v.eval e) Fin.elim0) := by
    funext j
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun j=>Fin.elim0 j) k) j <;> rfl
  rw [h]
  rfl

/-- Distinct tagged components of a grouped row have disjoint
numerical addresses; equal tags determine the original input. -/
def tagCollision (parity : GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (i j : Nat) (u v z : NTerm) :
    StandardProof B truth [.arith eq [u,v] true,(tagGraph i u z).neg,(tagGraph j v z).neg] :=
  .arithmeticClause _ (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> trivial) (by
    intro env
    cases hu : truth (graphSymbol tagPairPR) [z.eval env,i,u.eval env]
    · exact ⟨graphSymbol tagPairPR,[z,.num i,u],false,by simp [tagGraph,graphAtom,Formula.neg],hu⟩
    · cases hv : truth (graphSymbol tagPairPR) [z.eval env,j,v.eval env]
      · exact ⟨graphSymbol tagPairPR,[z,.num j,v],false,by simp [tagGraph,graphAtom,Formula.neg],hv⟩
      · refine ⟨eq,[u,v],true,by simp,?_⟩
        apply (hEq _ _).mpr
        have he:=((tagGraphExact parity i u z env).mp hu).symm.trans ((tagGraphExact parity j v z env).mp hv)
        have ee:=congrArg Aperture.Batch.decode he
        simp only [Aperture.Batch.decoded,Prod.mk.injEq] at ee
        exact ee.2)

def tagDisjoint (parity : GraphParity truth) (i j : Nat) (hne : i≠j) (u v z : NTerm) :
    StandardProof B truth [(tagGraph i u z).neg,(tagGraph j v z).neg] :=
  .arithmeticClause _ (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> trivial) (by
    intro env
    cases hu : truth (graphSymbol tagPairPR) [z.eval env,i,u.eval env]
    · exact ⟨graphSymbol tagPairPR,[z,.num i,u],false,by simp [tagGraph,graphAtom,Formula.neg],hu⟩
    · cases hv : truth (graphSymbol tagPairPR) [z.eval env,j,v.eval env]
      · exact ⟨graphSymbol tagPairPR,[z,.num j,v],false,by simp [tagGraph,graphAtom,Formula.neg],hv⟩
      · have he:=((tagGraphExact parity i u z env).mp hu).symm.trans ((tagGraphExact parity j v z env).mp hv)
        have ee:=congrArg Aperture.Batch.decode he
        simp only [Aperture.Batch.decoded,Prod.mk.injEq] at ee
        exact False.elim (hne ee.1))

/-- The old row at tag i is represented by one component of the
grouped row level. The graph is literal arithmetic, not a new row. -/
def taggedMember (level i : Nat) (v : NTerm) : Formula :=
  .all (.disj (tagGraph i (v.rename Nat.succ) (.var 0)).neg (.row level (.var 0) true))

theorem taggedMemberRename (level i : Nat) (v : NTerm) (r : Nat→Nat) :
    (taggedMember level i v).rename r=taggedMember level i (v.rename r) := by cases v <;> rfl

theorem taggedMemberAt (level i : Nat) (v : NTerm) :
    (taggedMember level i (.var 0)).at v=taggedMember level i v := by cases v <;> rfl

theorem taggedMemberUnary (level i : Nat) :
    ∀ x∈(taggedMember level i (.var 0)).free,x=0 := by
  simp [taggedMember,tagGraph,graphAtom,Formula.free,Formula.free_neg,NTerm.free,NTerm.rename,bindFree]

def taggedMemberRead {Γ : Sequent} (level i : Nat) (v z : NTerm)
    (h : Derives B truth Γ (taggedMember level i v))
    (g : Derives B truth Γ (tagGraph i v z)) : Derives B truth Γ (.row level z true) := by
  have d:=allElim z h
  have he : ((Formula.disj (tagGraph i (v.rename Nat.succ) (.var 0)).neg (.row level (.var 0) true))).at z =
      ND.imp (tagGraph i v z) (.row level z true) := by cases v <;> cases z <;> rfl
  rw [he] at d
  exact impElim d g

#print axioms tagDisjoint
#print axioms taggedMemberRead
end ParameterFreeReaders.Buchholz.ID.Candidates
