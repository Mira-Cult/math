import ParameterFreeReadersCoding.RelativeTableRules
import ParameterFreeReadersCoding.SpecWitnessRule
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (useSequent em)
open Candidates.ND (Derives hyp theoremIn impIntro impElim andIntro andLeft andRight orElim existsElim imp)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def tableInvariantInitial (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r : NTerm) :
    StandardProof B truth [tableInvariant i lt R r (.num 0) r] := by
  change Derives B truth [] (tableInvariant i lt R r (.num 0) r)
  unfold tableInvariant
  apply impIntro
  refine andIntro (hyp List.mem_cons_self) ?_
  apply tableAgreeIntro _ _ _ hR
  let r':=shiftT3 r
  let j : NTerm := .var 2
  let y : NTerm := .var 1
  let z : NTerm := .var 0
  let L:=graphAtom pathLookupPR [y,j] z
  let V:=branchValue i lt R r' j y
  let H:=Formula.arith lt [j,.num 1] true
  let Γ:=[L,V,H,graphAtom lengthPR [r'] (.num 1)]
  change Derives B truth Γ (graphAtom pathLookupPR [r',j] z)
  have hj : Derives B truth Γ (.arith eq [j,.num 0] true) := by
    apply useSequent [H] (ltOneZero lt eq hLt hEq j)
    intro a ha; have e:=List.mem_singleton.mp ha; subst a; exact hyp (by simp [Γ])
  let E:=Formula.arith eq [j,.num 0] true
  have hV : Derives B truth Γ (branchValue i lt R r' (.num 0) y) := by
    apply useSequent [V,E] (branchIndexTransport i lt eq R hR hEq r' j (.num 0) y)
    intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    by_cases he : a=V
    · subst a; exact hyp (by simp [Γ])
    · have e:=ha.resolve_left he; subst a; exact hj
  have hy : Derives B truth Γ (.arith eq [y,r'] true) := by
    apply useSequent [branchValue i lt R r' (.num 0) y] (relativeBranchRoot parity i lt eq R hR hEq r' y)
    intro a ha; have e:=List.mem_singleton.mp ha; subst a; exact hV
  apply useSequent [L,.arith eq [y,r'] true] (lookupTransportTable parity eq hEq y r' j z)
  intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he : a=L
  · subst a; exact hyp List.mem_cons_self
  · have e:=ha.resolve_left he; subst a; exact hy

/-- Given two adjacent canonical branch nodes joined by one appended
cell, agreement of all old cells is inherited at the successor.
The new last cell is matched by uniqueness of the canonical branch
value. This proof takes place inside the actual finite ID theory. -/
def tableAgreementStepBody (parity : PRSource.GraphParity truth) (i lt eq : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (r k u v a j y z : NTerm) (Γ : Sequent)
    (oldAgree : Derives B truth Γ (tableAgreement i lt R r k u))
    (oldLen : Derives B truth Γ (graphAtom lengthPR [u] k.succ))
    (append : Derives B truth Γ (graphAtom pathExtendPR [u,a] v))
    (newBranch : Derives B truth Γ (branchValue i lt R r k.succ v))
    (within : Derives B truth Γ (.arith lt [j,k.succ.succ] true))
    (branchJ : Derives B truth Γ (branchValue i lt R r j y))
    (lookupJ : Derives B truth Γ (graphAtom pathLookupPR [y,j] z)) :
    Derives B truth Γ (graphAtom pathLookupPR [v,j] z) := by
  let C:=Formula.arith lt [j,k.succ] true
  let L:=graphAtom pathLookupPR [u,j] z
  let G:=graphAtom lengthPR [u] k.succ
  let A:=graphAtom pathExtendPR [u,a] v
  let P:=Formula.arith lt [j,k.succ.succ] true
  let V:=branchValue i lt R r j y
  let L' := graphAtom pathLookupPR [y,j] z
  have inc (q : Formula) (D : Formula) (d : Derives B truth Γ q) :
      Derives B truth (D::Γ) q := Candidates.ND.weaken (by intro b hb; exact List.mem_cons_of_mem _ hb) d
  apply orElim (em Γ C)
  · let Δ:=C::Γ
    have hC : Derives B truth Δ C := hyp List.mem_cons_self
    have hL : Derives B truth Δ L := tableAgreeElim i lt R hR r k u j y z Δ
      (inc _ _ oldAgree) hC (inc _ _ branchJ) (inc _ _ lookupJ)
    apply useSequent [G,A,L,C] (lookupExtendForward parity lt hLt u a v k.succ j z)
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases he : q=G
    · subst q; exact inc _ _ oldLen
    · have he':=hq.resolve_left he
      by_cases hA : q=A
      · subst q; exact inc _ _ append
      · have he'':=he'.resolve_left hA
        by_cases hL' : q=L
        · subst q; exact hL
        · have e:=he''.resolve_left hL'; subst q; exact hC
  · let Δ:=C.neg::Γ
    let E:=Formula.arith eq [j,k.succ] true
    have he : Derives B truth Δ E := by
      apply useSequent [P,C.neg] (ltNextEqual lt eq hLt hEq j k.succ)
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e : q=P
      · subst q; exact inc _ _ within
      · have e':=hq.resolve_left e; subst q; exact hyp List.mem_cons_self
    let V' := branchValue i lt R r k.succ y
    let N := branchValue i lt R r k.succ v
    have hy : Derives B truth Δ V' := by
      apply useSequent [V,E] (branchIndexTransport i lt eq R hR hEq r j k.succ y)
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e : q=V
      · subst q; exact inc _ _ branchJ
      · have e':=hq.resolve_left e; subst q; exact he
    let F:=Formula.arith eq [y,v] true
    have hf : Derives B truth Δ F := by
      apply useSequent [V',N] (relativeBranchUnique parity i lt eq R hR hLt hEq r k.succ y v)
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e : q=V'
      · subst q; exact hy
      · have e':=hq.resolve_left e; subst q; exact inc _ _ newBranch
    apply useSequent [L',F] (lookupTransportTable parity eq hEq y v j z)
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases e : q=L'
    · subst q; exact inc _ _ lookupJ
    · have e':=hq.resolve_left e; subst q; exact hf

#print axioms tableInvariantInitial
#print axioms tableAgreementStepBody
end ParameterFreeReaders.Buchholz.ID.ND
