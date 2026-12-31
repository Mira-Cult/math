import ParameterFreeReadersCoding.OraclePrefixRules
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename graphBody)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (inst2 inst2_subst inst2_rename shiftAssignment useSequent withGraph)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight existsElim existsIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def oraclePrefixRecordGrow (parity : PRSource.GraphParity truth) (lt eq : Nat) (Q : Formula)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (root u n a v : NTerm) (ρ : Nat→NTerm) :
    Derives B truth [oraclePrefixRecord lt Q root u n ρ,inst2 Q a n ρ,graphAtom pathExtendPR [u,a] v]
      (oraclePrefixRecord lt Q root v n.succ ρ) := by
  let P:=oraclePrefixRecord lt Q root u n ρ
  let E:=inst2 Q a n ρ
  let G:=graphAtom pathExtendPR [u,a] v
  let Γ:=[P,E,G]
  have hP : Derives B truth Γ P := hyp List.mem_cons_self
  have hn : Derives B truth Γ (.arith lt [.num 0,n] true) := andLeft hP
  let D:=graphAtom lengthPR [u] n
  have hD : Derives B truth Γ D := andLeft (andRight hP)
  let R:=graphAtom pathLookupPR [u,.num 0] root
  have hR : Derives B truth Γ R := andLeft (andRight (andRight hP))
  change Derives B truth Γ (.conj (.arith lt [.num 0,n.succ] true) (.conj (graphAtom lengthPR [v] n.succ) (.conj (graphAtom pathLookupPR [v,.num 0] root) (oraclePrefixAll lt Q v n.succ ρ))))
  apply andIntro
  · apply theoremIn
    apply StandardProof.arithmetic
    intro e
    apply (hLt _ _).mpr
    change 0<n.succ.eval e
    rw [NTerm.succ,NTerm.eval_add]; omega
  · apply andIntro
    · apply useSequent [D,G] (pathLengthStep parity u a v n)
      intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      by_cases he:z=D
      · subst z; exact hD
      · have e:=hz.resolve_left he; subst z; exact hyp (by simp [Γ,G])
    · apply andIntro
      · apply useSequent [D,G,R,.arith lt [.num 0,n] true] (lookupExtendForward parity lt hLt u a v n (.num 0) root)
        intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        by_cases he:z=D
        · subst z; exact hD
        · have h:=hz.resolve_left he
          by_cases he':z=G
          · subst z; exact hyp (by simp [Γ,G])
          · have h':=h.resolve_left he'
            by_cases he'':z=R
            · subst z; exact hR
            · have e:=h'.resolve_left he''; subst z; exact hn
      · apply oraclePrefixAllIntro
        let root':=shiftT2 root
        let u':=shiftT2 u
        let n':=shiftT2 n
        let a':=shiftT2 a
        let v':=shiftT2 v
        let ρ':=shiftAssignment (shiftAssignment ρ)
        let j : NTerm:=.var 1
        let z : NTerm:=.var 0
        let L:=graphAtom pathLookupPR [v',j] z
        let H:=Formula.arith lt [j,n'.succ] true
        let H₀:=Formula.arith lt [.num 0,j] true
        let P':=oraclePrefixRecord lt Q root' u' n' ρ'
        let E':=inst2 Q a' n' ρ'
        let G':=graphAtom pathExtendPR [u',a'] v'
        let Δ:=[L,H,H₀,P',E',G']
        unfold oraclePrefixContext Γ P E G
        simp only [List.map_cons,List.map_nil,oraclePrefixRecordRename,inst2_rename,graphRename]
        have hs (t : NTerm) : t.succ.rename Nat.succ=(t.rename Nat.succ).succ := by cases t <;> rfl
        simp only [shiftT2,hs]
        change Derives B truth Δ (inst2 Q z j ρ')
        have hP' : Derives B truth Δ P' := hyp (by simp [Δ])
        have hE' : Derives B truth Δ E' := hyp (by simp [Δ])
        have hG' : Derives B truth Δ G' := hyp (by simp [Δ])
        have hH : Derives B truth Δ H := hyp (by simp [Δ])
        have hH₀ : Derives B truth Δ H₀ := hyp (by simp [Δ])
        exact oraclePrefixStepBody parity lt eq Q hLt hEq u' n' a' v' j z ρ' Δ
          (andRight (andRight (andRight hP'))) (andLeft (andRight hP')) hG' hE' hH₀ hH (hyp List.mem_cons_self)

def oraclePrefixChild (lt : Nat) (Q : Formula) (root u : NTerm) (ρ : Nat→NTerm) : Formula :=
  .ex (.conj (appendRel (u.rename Nat.succ) (.var 0))
    (oraclePrefix lt Q (root.rename Nat.succ) (.var 0) (shiftAssignment ρ)))

theorem oraclePrefixChildRename (lt : Nat) (Q : Formula) (root u : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (oraclePrefixChild lt Q root u ρ).rename r=
      oraclePrefixChild lt Q (root.rename r) (u.rename r) (fun i=>(ρ i).rename r) := by
  rw [Formula.rename_as_subst]
  simp only [oraclePrefixChild,Formula.subst,appendRelSubst,oraclePrefixSubst,shiftAssignment,renameShiftSub,←NTerm.rename_as_subst]
  rfl

theorem oraclePrefixChildAt (lt : Nat) (Q : Formula) (root u v : NTerm) (ρ : Nat→NTerm) :
    (Formula.conj (appendRel (u.rename Nat.succ) (.var 0))
      (oraclePrefix lt Q (root.rename Nat.succ) (.var 0) (shiftAssignment ρ))).at v=
      .conj (appendRel u v) (oraclePrefix lt Q root v ρ) := by
  simp only [Formula.at,Formula.subst,appendRelSubst,oraclePrefixSubst,shiftAssignment,shiftCancel]
  rfl

theorem appendRelAt (u v a : NTerm) :
    (graphAtom pathExtendPR [u.rename Nat.succ,.var 0] (v.rename Nat.succ)).at a=
      graphAtom pathExtendPR [u,a] v := by
  simp only [Formula.at,graphSubst,List.map_cons,List.map_nil,shiftCancel]
  rfl

/-- The finite prefix extends by one actual cell whenever every key
has an entry satisfying the specified arithmetic predicate.
No external path, countable choice, or standard numeral assumption. -/
def oraclePrefixGrow (parity : PRSource.GraphParity truth) (lt eq : Nat) (Q : Formula)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (entryTotal : ∀ k ρ, StandardProof B truth [oracleEntryTotal Q k ρ])
    (root u : NTerm) (ρ : Nat→NTerm) :
    Derives B truth [oraclePrefix lt Q root u ρ] (oraclePrefixChild lt Q root u ρ) := by
  let P:=oraclePrefix lt Q root u ρ
  let Γ:=[P]
  apply existsElim (hyp List.mem_cons_self : Derives B truth Γ P)
  rw [oraclePrefixChildRename]
  let root₁:=root.rename Nat.succ
  let u₁:=u.rename Nat.succ
  let ρ₁:=shiftAssignment ρ
  let n : NTerm:=.var 0
  let P₁:=oraclePrefixRecord lt Q root₁ u₁ n ρ₁
  let Γ₁:=P₁::Γ.map (Formula.rename Nat.succ)
  change Derives B truth Γ₁ (oraclePrefixChild lt Q root₁ u₁ ρ₁)
  have hT : Derives B truth Γ₁ (oracleEntryTotal Q n ρ₁) := theoremIn (entryTotal _ _)
  apply existsElim hT
  rw [oraclePrefixChildRename]
  let root₂:=root₁.rename Nat.succ
  let u₂:=u₁.rename Nat.succ
  let n₂:=n.rename Nat.succ
  let ρ₂:=shiftAssignment ρ₁
  let a : NTerm:=.var 0
  let E₂:=inst2 Q a n₂ ρ₂
  let P₂:=oraclePrefixRecord lt Q root₂ u₂ n₂ ρ₂
  let Γ₂:=E₂::P₂::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  unfold Γ₁ P₁
  simp only [List.map_cons,oraclePrefixRecordRename]
  change Derives B truth Γ₂ (oraclePrefixChild lt Q root₂ u₂ ρ₂)
  apply withGraph parity pathExtendPR [u₂,a] rfl
  simp only [Γ₂,List.map_cons,graphBody,inst2_rename,oraclePrefixRecordRename,oraclePrefixChildRename]
  unfold E₂ P₂
  simp only [inst2_rename,oraclePrefixRecordRename]
  let root₃:=root₂.rename Nat.succ
  let u₃:=u₂.rename Nat.succ
  let n₃:=n₂.rename Nat.succ
  let a₃:=a.rename Nat.succ
  let ρ₃:=shiftAssignment ρ₂
  let v : NTerm:=.var 0
  let G:=graphAtom pathExtendPR [u₃,a₃] v
  let E₃:=inst2 Q a₃ n₃ ρ₃
  let P₃:=oraclePrefixRecord lt Q root₃ u₃ n₃ ρ₃
  let Δ:=G::E₃::P₃::((Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  change Derives B truth Δ (oraclePrefixChild lt Q root₃ u₃ ρ₃)
  unfold oraclePrefixChild
  apply existsIntro v
  rw [oraclePrefixChildAt]
  apply andIntro
  · unfold appendRel
    apply existsIntro a₃
    rw [appendRelAt]
    exact hyp List.mem_cons_self
  · unfold oraclePrefix
    apply existsIntro n₃.succ
    rw [oraclePrefixAt]
    apply useSequent [P₃,E₃,G] (oraclePrefixRecordGrow parity lt eq Q hLt hEq root₃ u₃ n₃ a₃ v ρ₃)
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    exact hyp (by rcases hz with rfl|rfl|rfl <;> simp [Δ])

#print axioms oraclePrefixRecordGrow
#print axioms oraclePrefixGrow
end ParameterFreeReaders.Buchholz.ID.ND
