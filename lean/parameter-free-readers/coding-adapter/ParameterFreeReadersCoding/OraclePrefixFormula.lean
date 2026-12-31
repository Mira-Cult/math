import ParameterFreeReadersCoding.OracleEnvRules
import ParameterFreeReadersCoding.WitnessFamilyCode
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (inst2 inst2_subst inst2_rename shiftAssignment)
open Candidates.ND (Derives imp allElim impElim existsIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- A finite prefix is correct for a fixed arbitrary arithmetic
entry predicate Q(value,key), with any ambient numeric parameters.
Only entries already present after the root header are constrained. -/
def oraclePrefixAll (lt : Nat) (Q : Formula) (u n : NTerm) (ρ : Nat→NTerm) : Formula :=
  .all (.all (imp (.arith lt [.num 0,.var 1] true)
    (imp (.arith lt [.var 1,shiftT2 n] true)
      (imp (graphAtom pathLookupPR [shiftT2 u,.var 1] (.var 0))
        (inst2 Q (.var 0) (.var 1) (shiftAssignment (shiftAssignment ρ)))))))

def oraclePrefixRecord (lt : Nat) (Q : Formula) (root u n : NTerm) (ρ : Nat→NTerm) : Formula :=
  .conj (.arith lt [.num 0,n] true)
    (.conj (graphAtom lengthPR [u] n)
      (.conj (graphAtom pathLookupPR [u,.num 0] root) (oraclePrefixAll lt Q u n ρ)))

def oraclePrefix (lt : Nat) (Q : Formula) (root u : NTerm) (ρ : Nat→NTerm) : Formula :=
  .ex (oraclePrefixRecord lt Q (root.rename Nat.succ) (u.rename Nat.succ) (.var 0) (shiftAssignment ρ))

def oracleEntryTotal (Q : Formula) (k : NTerm) (ρ : Nat→NTerm) : Formula :=
  .ex (inst2 Q (.var 0) (k.rename Nat.succ) (shiftAssignment ρ))

theorem oraclePrefixAllSubst (lt : Nat) (Q : Formula) (u n : NTerm) (ρ σ : Nat→NTerm) :
    (oraclePrefixAll lt Q u n ρ).subst σ=
      oraclePrefixAll lt Q (u.subst σ) (n.subst σ) (fun i=>(ρ i).subst σ) := by
  simp only [oraclePrefixAll,Formula.subst,imp,Formula.neg_subst,List.map_cons,List.map_nil,
    shiftT2Lift,graphSubst,inst2_subst,shiftAssignment,renameShiftSub]
  rfl

theorem oraclePrefixRecordSubst (lt : Nat) (Q : Formula) (root u n : NTerm) (ρ σ : Nat→NTerm) :
    (oraclePrefixRecord lt Q root u n ρ).subst σ=
      oraclePrefixRecord lt Q (root.subst σ) (u.subst σ) (n.subst σ) (fun i=>(ρ i).subst σ) := by
  simp only [oraclePrefixRecord,Formula.subst,List.map_cons,List.map_nil,graphSubst,oraclePrefixAllSubst]
  rfl

theorem oraclePrefixSubst (lt : Nat) (Q : Formula) (root u : NTerm) (ρ σ : Nat→NTerm) :
    (oraclePrefix lt Q root u ρ).subst σ=
      oraclePrefix lt Q (root.subst σ) (u.subst σ) (fun i=>(ρ i).subst σ) := by
  simp only [oraclePrefix,Formula.subst,oraclePrefixRecordSubst,shiftAssignment,renameShiftSub]
  rfl

theorem oraclePrefixRename (lt : Nat) (Q : Formula) (root u : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (oraclePrefix lt Q root u ρ).rename r=
      oraclePrefix lt Q (root.rename r) (u.rename r) (fun i=>(ρ i).rename r) := by
  rw [Formula.rename_as_subst,oraclePrefixSubst,←NTerm.rename_as_subst,←NTerm.rename_as_subst]
  congr 1

theorem oraclePrefixRecordRename (lt : Nat) (Q : Formula) (root u n : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (oraclePrefixRecord lt Q root u n ρ).rename r=
      oraclePrefixRecord lt Q (root.rename r) (u.rename r) (n.rename r) (fun i=>(ρ i).rename r) := by
  rw [Formula.rename_as_subst,oraclePrefixRecordSubst,←NTerm.rename_as_subst,←NTerm.rename_as_subst,←NTerm.rename_as_subst]
  congr 1

theorem oracleEntryTotalRename (Q : Formula) (k : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (oracleEntryTotal Q k ρ).rename r=oracleEntryTotal Q (k.rename r) (fun i=>(ρ i).rename r) := by
  rw [Formula.rename_as_subst]
  simp only [oracleEntryTotal,Formula.subst,inst2_subst,shiftAssignment,renameShiftSub,←NTerm.rename_as_subst]
  rfl

theorem oraclePrefixAt (lt : Nat) (Q : Formula) (root u n : NTerm) (ρ : Nat→NTerm) :
    (oraclePrefixRecord lt Q (root.rename Nat.succ) (u.rename Nat.succ) (.var 0) (shiftAssignment ρ)).at n=
      oraclePrefixRecord lt Q root u n ρ := by
  rw [Formula.at,oraclePrefixRecordSubst,shiftCancel,shiftCancel]
  have e : (fun i=>(shiftAssignment ρ i).subst (argSub n))=ρ := by
    funext i; exact shiftCancel _ _
  rw [e]; rfl

theorem oraclePrefixAtJ (lt : Nat) (Q : Formula) (u n j : NTerm) (ρ : Nat→NTerm) :
    (Formula.all (imp (.arith lt [.num 0,.var 1] true)
      (imp (.arith lt [.var 1,shiftT2 n] true)
      (imp (graphAtom pathLookupPR [shiftT2 u,.var 1] (.var 0))
        (inst2 Q (.var 0) (.var 1) (shiftAssignment (shiftAssignment ρ))))))).at j=
    .all (imp (.arith lt [.num 0,j.rename Nat.succ] true)
      (imp (.arith lt [j.rename Nat.succ,n.rename Nat.succ] true)
      (imp (graphAtom pathLookupPR [u.rename Nat.succ,j.rename Nat.succ] (.var 0))
        (inst2 Q (.var 0) (j.rename Nat.succ) (shiftAssignment ρ))))) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,List.map_cons,List.map_nil,
    graphSubst,inst2_subst,shiftT2,shiftAssignment,renameShiftSub,shiftCancel]
  rfl

theorem oraclePrefixAtZ (lt : Nat) (Q : Formula) (u n j z : NTerm) (ρ : Nat→NTerm) :
    (imp (.arith lt [.num 0,j.rename Nat.succ] true)
      (imp (.arith lt [j.rename Nat.succ,n.rename Nat.succ] true)
      (imp (graphAtom pathLookupPR [u.rename Nat.succ,j.rename Nat.succ] (.var 0))
        (inst2 Q (.var 0) (j.rename Nat.succ) (shiftAssignment ρ))))).at z=
    imp (.arith lt [.num 0,j] true)
      (imp (.arith lt [j,n] true) (imp (graphAtom pathLookupPR [u,j] z) (inst2 Q z j ρ))) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,List.map_cons,List.map_nil,
    graphSubst,inst2_subst,shiftAssignment,shiftCancel]
  rfl

def oraclePrefixAllElim (lt : Nat) (Q : Formula) (u n j z : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (oraclePrefixAll lt Q u n ρ))
    (h₀ : Derives B truth Γ (.arith lt [.num 0,j] true))
    (hj : Derives B truth Γ (.arith lt [j,n] true))
    (hz : Derives B truth Γ (graphAtom pathLookupPR [u,j] z)) :
    Derives B truth Γ (inst2 Q z j ρ) := by
  have d₁:=allElim j d
  rw [oraclePrefixAtJ] at d₁
  have d₂:=allElim z d₁
  rw [oraclePrefixAtZ] at d₂
  exact impElim (impElim (impElim d₂ h₀) hj) hz

#print axioms oraclePrefixAllElim
#print axioms oraclePrefixRecordRename
end ParameterFreeReaders.Buchholz.ID.ND
