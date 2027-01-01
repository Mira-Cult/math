import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveRelative
import ParameterFreeReadersCoding.RelativePathExistence
import ParameterFreeReadersCoding.RelativePathAgreement
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID
namespace Candidates.PRAReady
open Aperture.Bridge
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}
theorem guardedArithmetic (gs : List Guard) (g : Guard)
    (h : ∀ env, (∀ a∈gs,a.holds truth env) → g.holds truth env)
    (c : ClauseProof history op (g.literal::gs.map Guard.falseLit)) :
    PRAReady history op (ND.guardedArithmetic (B:=B) gs g h) := by
  intro A hA
  have e : A=g.literal::gs.map Guard.falseLit := by
    simpa [ND.guardedArithmetic,StandardProof.atomicRoster] using hA
  rwa [e]
theorem arithmeticClause (Γ : Sequent) (ha : ∀ A∈Γ,A.arithmeticLiteral)
    (ht : ∀ env,∃ s args b,Formula.arith s args b∈Γ ∧ truth s (args.map (NTerm.eval env))=b)
    (h : ClauseProof history op Γ) :
    PRAReady history op (.arithmeticClause (B:=B) Γ ha ht) :=
  atomic Γ ha ht h
end Candidates.PRAReady

theorem relativeRenameSucc (n : NTerm) (r : Nat→Nat) : n.succ.rename r=(n.rename r).succ := by cases n <;> rfl

theorem minRelBadAtY (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (x w : NTerm) :
    (ND.minRelBad i lt R (.var 0) (x.rename Nat.succ)).at w=ND.minRelBad i lt R w x := by
  unfold Formula.at
  rw [ND.minRelBadSubst _ _ _ hR,ND.shiftCancel]
  rfl

theorem minRelBadAtX (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (x w : NTerm) :
    (ND.minRelBad i lt R (x.rename Nat.succ) (.var 0)).at w=ND.minRelBad i lt R x w := by
  unfold Formula.at
  rw [ND.minRelBadSubst _ _ _ hR,ND.shiftCancel]
  rfl

theorem minRelBadNegAtY (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (x w : NTerm) :
    (ND.minRelBad i lt R (.var 0) (x.rename Nat.succ)).neg.at w=(ND.minRelBad i lt R w x).neg := by
  unfold Formula.at
  rw [Formula.neg_subst]
  exact congrArg Formula.neg (minRelBadAtY i lt R hR x w)

theorem minRelBadNegAtX (i lt : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (x w : NTerm) :
    (ND.minRelBad i lt R (x.rename Nat.succ) (.var 0)).neg.at w=(ND.minRelBad i lt R x w).neg := by
  unfold Formula.at
  rw [Formula.neg_subst]
  exact congrArg Formula.neg (minRelBadAtX i lt R hR x w)
namespace Candidates
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
theorem relativeTrichotomyPRA (history : PR 2) (op : PR 3) (u v : NTerm) :
    ClauseProof history op [.arith ltSymbol [v,u] true,.arith ltSymbol [u,v] true,.arith eqSymbol [u,v] true] := by
  apply clauseProofOfModel _ _ _ (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν
  rcases leOrLt ((praNTerm u).val ν) ((praNTerm v).val ν) with h|h
  · rcases ltOrEq h with h|h
    · exact ⟨_,by simp,(ltAtomModel history op u v ν).mpr h⟩
    · exact ⟨_,by simp,(eqAtomModel history op u v ν).mpr h⟩
  · exact ⟨_,by simp,(ltAtomModel history op v u ν).mpr h⟩
theorem ltTransportTargetPRA (history : PR 2) (op : PR 3) (x y z : NTerm) :
    ClauseProof history op [.arith ltSymbol [x,z] true,.arith ltSymbol [x,y] false,.arith eqSymbol [y,z] false] := by
  apply arithmeticImpModel history op _ [.arith ltSymbol [x,y] true,.arith eqSymbol [y,z] true] (by trivial) (by simp [Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hl := (ltAtomModel history op x y ν).mp (h _ (by simp))
  have he := (eqAtomModel history op y z ν).mp (h _ (by simp))
  exact (ltAtomModel history op x z ν).mpr (by rwa [he] at hl)

end Candidates

theorem pathsAgreeAt (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (n m r u v x : NTerm) :
    (ND.pathsAgree i lt eq R (n.rename Nat.succ) (m.rename Nat.succ) (r.rename Nat.succ)
      (u.rename Nat.succ) (v.rename Nat.succ) (.var 0)).at x=ND.pathsAgree i lt eq R n m r u v x := by
  unfold Formula.at
  rw [ND.pathsAgreeSubst _ _ _ _ hR,ND.shiftCancel,ND.shiftCancel,ND.shiftCancel,ND.shiftCancel,ND.shiftCancel]
  rfl

theorem pathsAgreeShiftAt (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (n m r u v : NTerm) :
    (ND.pathsAgree i lt eq R (n.rename Nat.succ) (m.rename Nat.succ) (r.rename Nat.succ)
      (u.rename Nat.succ) (v.rename Nat.succ) (.var 0)).shiftParams.at (.var 0 : NTerm).succ =
      ND.pathsAgree i lt eq R (n.rename Nat.succ) (m.rename Nat.succ) (r.rename Nat.succ)
        (u.rename Nat.succ) (v.rename Nat.succ) (.var 0 : NTerm).succ := by
  have ht (x : NTerm) : ((x.rename Nat.succ).rename (renLift Nat.succ)).subst (argSub (.var 0 : NTerm).succ)=x.rename Nat.succ := by cases x <;> rfl
  unfold Formula.shiftParams Formula.at
  rw [ND.pathsAgreeRename _ _ _ _ hR,ND.pathsAgreeSubst _ _ _ _ hR,ht,ht,ht,ht,ht]
  rfl

end ParameterFreeReaders.Buchholz.ID
