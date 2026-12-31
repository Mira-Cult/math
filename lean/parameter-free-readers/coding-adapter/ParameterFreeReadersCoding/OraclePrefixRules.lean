import ParameterFreeReadersCoding.OraclePrefixFormula
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (Guard graphGuard inst2 inst2_subst inst2_rename shiftAssignment useSequent em)
open Candidates.ND (Derives hyp theoremIn allIntro impIntro andIntro andLeft andRight orElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def oraclePrefixContext (lt : Nat) (u n : NTerm) (Γ : Sequent) : Sequent :=
  graphAtom pathLookupPR [shiftT2 u,.var 1] (.var 0)::
  .arith lt [.var 1,shiftT2 n] true::
  .arith lt [.num 0,.var 1] true::
  (Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)

def oraclePrefixAllIntro (lt : Nat) (Q : Formula) (u n : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (d : Derives B truth (oraclePrefixContext lt u n Γ)
      (inst2 Q (.var 0) (.var 1) (shiftAssignment (shiftAssignment ρ)))) :
    Derives B truth Γ (oraclePrefixAll lt Q u n ρ) := by
  unfold oraclePrefixAll
  exact allIntro (allIntro (impIntro (impIntro (impIntro d))))

def lookupTransportIndex (parity : PRSource.GraphParity truth) (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (u j k z : NTerm) :
    StandardProof B truth [graphAtom pathLookupPR [u,k] z,(graphAtom pathLookupPR [u,j] z).neg,.arith eq [j,k] false] := by
  apply guardedArithmetic [graphGuard pathLookupPR [u,j] z,⟨eq,[j,k],true⟩] (graphGuard pathLookupPR [u,k] z)
  intro env h
  have hz:=(pathLookupGuard parity _ _ _ _).mp (h _ List.mem_cons_self)
  have he:=(hEq _ _).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  apply (pathLookupGuard parity _ _ _ _).mpr
  rw [←he]
  exact hz

def entryTransportIndex (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (Q : Formula) (x j k : NTerm) (ρ : Nat→NTerm) :
    StandardProof B truth [inst2 Q x k ρ,(inst2 Q x j ρ).neg,.arith eq [j,k] false] := by
  let F:=inst2 Q (x.rename Nat.succ) (.var 0) (shiftAssignment ρ)
  have d:=StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq F j k
  have e (a : NTerm) : F.at a=inst2 Q x a ρ := by
    unfold F Formula.at
    rw [inst2_subst,shiftCancel]
    congr 1
    funext i; exact shiftCancel _ _
  rw [e,e] at d
  exact .weaken (by simp [Sequent.Sub]) d

def entryTransportValue (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (Q : Formula) (x y j : NTerm) (ρ : Nat→NTerm) :
    StandardProof B truth [inst2 Q y j ρ,(inst2 Q x j ρ).neg,.arith eq [x,y] false] := by
  let F:=inst2 Q (.var 0) (j.rename Nat.succ) (shiftAssignment ρ)
  have d:=StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq F x y
  have e (a : NTerm) : F.at a=inst2 Q a j ρ := by
    unfold F Formula.at
    rw [inst2_subst,shiftCancel]
    congr 1
    funext i; exact shiftCancel _ _
  rw [e,e] at d
  exact .weaken (by simp [Sequent.Sub]) d

/-- A single appended entry preserves the arbitrary arithmetic
correctness predicate of all finite table cells. -/
def oraclePrefixStepBody (parity : PRSource.GraphParity truth) (lt eq : Nat) (Q : Formula)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (u n a v j z : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (old : Derives B truth Γ (oraclePrefixAll lt Q u n ρ))
    (len : Derives B truth Γ (graphAtom lengthPR [u] n))
    (append : Derives B truth Γ (graphAtom pathExtendPR [u,a] v))
    (entry : Derives B truth Γ (inst2 Q a n ρ))
    (h₀ : Derives B truth Γ (.arith lt [.num 0,j] true))
    (hj : Derives B truth Γ (.arith lt [j,n.succ] true))
    (hz : Derives B truth Γ (graphAtom pathLookupPR [v,j] z)) :
    Derives B truth Γ (inst2 Q z j ρ) := by
  let H:=Formula.arith lt [j,n] true
  let D:=graphAtom lengthPR [u] n
  let A:=graphAtom pathExtendPR [u,a] v
  let L:=graphAtom pathLookupPR [v,j] z
  let P:=Formula.arith lt [j,n.succ] true
  have inc (q C : Formula) (d : Derives B truth Γ q) : Derives B truth (C::Γ) q :=
    Candidates.ND.weaken (by intro b hb; exact List.mem_cons_of_mem _ hb) d
  apply orElim (em Γ H)
  · let Δ:=H::Γ
    have hh : Derives B truth Δ H := hyp List.mem_cons_self
    have hL : Derives B truth Δ (graphAtom pathLookupPR [u,j] z) := by
      apply useSequent [D,A,L,H] (pathLookupStepOld parity lt hLt u a v n j z)
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e:q=D
      · subst q; exact inc _ _ len
      · have h:=hq.resolve_left e
        by_cases e':q=A
        · subst q; exact inc _ _ append
        · have h':=h.resolve_left e'
          by_cases e'':q=L
          · subst q; exact inc _ _ hz
          · have he:=h'.resolve_left e''; subst q; exact hh
    exact oraclePrefixAllElim lt Q u n j z ρ Δ (inc _ _ old) (inc _ _ h₀) hh hL
  · let Δ:=H.neg::Γ
    let E:=Formula.arith eq [j,n] true
    have he : Derives B truth Δ E := by
      apply useSequent [P,H.neg] (ltNextEqual lt eq hLt hEq j n)
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e:q=P
      · subst q; exact inc _ _ hj
      · have h:=hq.resolve_left e; subst q; exact hyp List.mem_cons_self
    let M:=graphAtom pathLookupPR [v,n] z
    have hm : Derives B truth Δ M := by
      apply useSequent [L,E] (lookupTransportIndex parity eq hEq v j n z)
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e:q=L
      · subst q; exact inc _ _ hz
      · have h:=hq.resolve_left e; subst q; exact he
    let F:=Formula.arith eq [z,a] true
    have hf : Derives B truth Δ F := by
      apply useSequent [D,A,M] (pathLookupStepLast parity eq hEq u a v n z)
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e:q=D
      · subst q; exact inc _ _ len
      · have h:=hq.resolve_left e
        by_cases e':q=A
        · subst q; exact inc _ _ append
        · have h':=h.resolve_left e'; subst q; exact hm
    let F':=Formula.arith eq [a,z] true
    have hf' : Derives B truth Δ F' := by
      apply useSequent [F] (eqSymClause eq hEq a z)
      intro q hq; have e:=List.mem_singleton.mp hq; subst q; exact hf
    let C:=inst2 Q a n ρ
    have hZ : Derives B truth Δ (inst2 Q z n ρ) := by
      apply useSequent [C,F'] (entryTransportValue eq hEq Q a z n ρ)
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e:q=C
      · subst q; exact inc _ _ entry
      · have h:=hq.resolve_left e; subst q; exact hf'
    let E':=Formula.arith eq [n,j] true
    have he' : Derives B truth Δ E' := by
      apply useSequent [E] (eqSymClause eq hEq n j)
      intro q hq; have e:=List.mem_singleton.mp hq; subst q; exact he
    let Z:=inst2 Q z n ρ
    apply useSequent [Z,E'] (entryTransportIndex eq hEq Q z n j ρ)
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases e:q=Z
    · subst q; exact hZ
    · have h:=hq.resolve_left e; subst q; exact he'

#print axioms oraclePrefixAllIntro
#print axioms oraclePrefixStepBody
end ParameterFreeReaders.Buchholz.ID.ND
