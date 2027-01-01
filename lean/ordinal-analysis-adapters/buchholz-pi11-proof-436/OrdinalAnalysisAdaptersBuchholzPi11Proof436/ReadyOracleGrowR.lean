import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProofArithmetic
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ParameterFreeReaders.PackedWords (lengthPR)
open ReadyProof
variable {B:Bank}
def oraclePrefixRecordGrowR (history : PR 2) (op : PR 3) (parity : PRSource.GraphParity (runtimeTruth history op)) (Q : Formula)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (root u n a v : NTerm) (ρ : Nat→NTerm) :
    ReadyProof.D B history op [oraclePrefixRecord ltSymbol Q root u n ρ,inst2 Q a n ρ,graphAtom pathExtendPR [u,a] v]
      (oraclePrefixRecord ltSymbol Q root v n.succ ρ) := by
  let P:=oraclePrefixRecord ltSymbol Q root u n ρ
  let E:=inst2 Q a n ρ
  let G:=graphAtom pathExtendPR [u,a] v
  let Γ:=[P,E,G]
  have hP : ReadyProof.D B history op Γ P := ReadyProof.hyp List.mem_cons_self
  have hn : ReadyProof.D B history op Γ (.arith ltSymbol [.num 0,n] true) := ReadyProof.andLeft hP
  let D:=graphAtom lengthPR [u] n
  have hD : ReadyProof.D B history op Γ D := ReadyProof.andLeft (ReadyProof.andRight hP)
  let R:=graphAtom pathLookupPR [u,.num 0] root
  have hR : ReadyProof.D B history op Γ R := ReadyProof.andLeft (ReadyProof.andRight (ReadyProof.andRight hP))
  change ReadyProof.D B history op Γ (.conj (.arith ltSymbol [.num 0,n.succ] true) (.conj (graphAtom lengthPR [v] n.succ) (.conj (graphAtom pathLookupPR [v,.num 0] root) (oraclePrefixAll ltSymbol Q v n.succ ρ))))
  apply ReadyProof.andIntro
  · apply ReadyProof.theoremIn
    apply ReadyProof.arithmetic ltSymbol [.num 0,n.succ] true _ (positiveSuccPRA history op n)
    intro e
    apply (hLt _ _).mpr
    change 0<n.succ.eval e
    rw [NTerm.succ,NTerm.eval_add]; omega
  · apply ReadyProof.andIntro
    · apply ReadyProof.useSequent [D,G] (wrapS (pathLengthStep parity u a v n) (PRAReady.pathLengthStep parity u a v n))
      intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      by_cases he:z=D
      · subst z; exact hD
      · have e:=hz.resolve_left he; subst z; exact ReadyProof.hyp (by simp [Γ,G])
    · apply ReadyProof.andIntro
      · apply ReadyProof.useSequent [D,G,R,.arith ltSymbol [.num 0,n] true] (wrapS (lookupExtendForward parity ltSymbol hLt u a v n (.num 0) root) (PRAReady.lookupExtendForward parity hLt u a v n (.num 0) root))
        intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        by_cases he:z=D
        · subst z; exact hD
        · have h:=hz.resolve_left he
          by_cases he':z=G
          · subst z; exact ReadyProof.hyp (by simp [Γ,G])
          · have h':=h.resolve_left he'
            by_cases he'':z=R
            · subst z; exact hR
            · have e:=h'.resolve_left he''; subst z; exact hn
      · apply prefixAllIntroR history op Q v n.succ ρ Γ
        let root':=shiftT2 root
        let u':=shiftT2 u
        let n':=shiftT2 n
        let a':=shiftT2 a
        let v':=shiftT2 v
        let ρ':=shiftAssignment (shiftAssignment ρ)
        let j : NTerm:=.var 1
        let z : NTerm:=.var 0
        let L:=graphAtom pathLookupPR [v',j] z
        let H:=Formula.arith ltSymbol [j,n'.succ] true
        let H₀:=Formula.arith ltSymbol [.num 0,j] true
        let P':=oraclePrefixRecord ltSymbol Q root' u' n' ρ'
        let E':=inst2 Q a' n' ρ'
        let G':=graphAtom pathExtendPR [u',a'] v'
        let Δ:=[L,H,H₀,P',E',G']
        unfold oraclePrefixContext Γ P E G
        simp only [List.map_cons,List.map_nil,oraclePrefixRecordRename,inst2_rename,graphRename]
        have hs (t : NTerm) : t.succ.rename Nat.succ=(t.rename Nat.succ).succ := by cases t <;> rfl
        simp only [shiftT2,hs]
        change ReadyProof.D B history op Δ (inst2 Q z j ρ')
        have hP' : ReadyProof.D B history op Δ P' := ReadyProof.hyp (by simp [Δ])
        have hE' : ReadyProof.D B history op Δ E' := ReadyProof.hyp (by simp [Δ])
        have hG' : ReadyProof.D B history op Δ G' := ReadyProof.hyp (by simp [Δ])
        have hH : ReadyProof.D B history op Δ H := ReadyProof.hyp (by simp [Δ])
        have hH₀ : ReadyProof.D B history op Δ H₀ := ReadyProof.hyp (by simp [Δ])
        exact oraclePrefixStepBodyR history op parity Q hLt hEq u' n' a' v' j z ρ' Δ
          (ReadyProof.andRight (ReadyProof.andRight (ReadyProof.andRight hP'))) (ReadyProof.andLeft (ReadyProof.andRight hP')) hG' hE' hH₀ hH (ReadyProof.hyp List.mem_cons_self)

def oraclePrefixGrowR (history : PR 2) (op : PR 3) (parity : PRSource.GraphParity (runtimeTruth history op)) (Q : Formula)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (entryTotal : ∀ k ρ, ReadyProof.S B history op [oracleEntryTotal Q k ρ])
    (root u : NTerm) (ρ : Nat→NTerm) :
    ReadyProof.D B history op [oraclePrefix ltSymbol Q root u ρ] (oraclePrefixChild ltSymbol Q root u ρ) := by
  let P:=oraclePrefix ltSymbol Q root u ρ
  let Γ:=[P]
  apply ReadyProof.existsElim (ReadyProof.hyp List.mem_cons_self : ReadyProof.D B history op Γ P)
  rw [oraclePrefixChildRename]
  let root₁:=root.rename Nat.succ
  let u₁:=u.rename Nat.succ
  let ρ₁:=shiftAssignment ρ
  let n : NTerm:=.var 0
  let P₁:=oraclePrefixRecord ltSymbol Q root₁ u₁ n ρ₁
  let Γ₁:=P₁::Γ.map (Formula.rename Nat.succ)
  change ReadyProof.D B history op Γ₁ (oraclePrefixChild ltSymbol Q root₁ u₁ ρ₁)
  have hT : ReadyProof.D B history op Γ₁ (oracleEntryTotal Q n ρ₁) := ReadyProof.theoremIn (entryTotal _ _)
  apply ReadyProof.existsElim hT
  rw [oraclePrefixChildRename]
  let root₂:=root₁.rename Nat.succ
  let u₂:=u₁.rename Nat.succ
  let n₂:=n.rename Nat.succ
  let ρ₂:=shiftAssignment ρ₁
  let a : NTerm:=.var 0
  let E₂:=inst2 Q a n₂ ρ₂
  let P₂:=oraclePrefixRecord ltSymbol Q root₂ u₂ n₂ ρ₂
  let Γ₂:=E₂::P₂::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  unfold Γ₁ P₁
  simp only [List.map_cons,oraclePrefixRecordRename]
  change ReadyProof.D B history op Γ₂ (oraclePrefixChild ltSymbol Q root₂ u₂ ρ₂)
  apply ReadyProof.withGraph parity pathExtendPR [u₂,a] rfl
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
  let P₃:=oraclePrefixRecord ltSymbol Q root₃ u₃ n₃ ρ₃
  let Δ:=G::E₃::P₃::((Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  change ReadyProof.D B history op Δ (oraclePrefixChild ltSymbol Q root₃ u₃ ρ₃)
  unfold oraclePrefixChild
  apply ReadyProof.existsIntro v
  rw [oraclePrefixChildAt]
  apply ReadyProof.andIntro
  · unfold appendRel
    apply ReadyProof.existsIntro a₃
    rw [appendRelAt]
    exact ReadyProof.hyp List.mem_cons_self
  · unfold oraclePrefix
    apply ReadyProof.existsIntro n₃.succ
    rw [oraclePrefixAt]
    apply ReadyProof.useSequent [P₃,E₃,G] (oraclePrefixRecordGrowR history op parity Q hLt hEq root₃ u₃ n₃ a₃ v ρ₃)
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    exact ReadyProof.hyp (by rcases hz with rfl|rfl|rfl <;> simp [Δ])


#print axioms oraclePrefixRecordGrowR
#print axioms oraclePrefixGrowR
end ParameterFreeReaders.Buchholz.ID.ND
