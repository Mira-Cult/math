import ParameterFreeReadersCoding.OraclePrefixPersistence
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (Guard useSequent)
open Candidates.ND (Derives hyp theoremIn andIntro existsIntro contradiction)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def impossibleBetweenZeroOne (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (j : NTerm) (Q : Formula) :
    StandardProof B truth [Q,.arith lt [.num 0,j] false,.arith lt [j,.num 1] false] := by
  let A:=Formula.arith lt [.num 0,j] false
  let C:=Formula.arith lt [j,.num 1] false
  have d : StandardProof B truth [A,C] := by
    apply StandardProof.arithmeticClause
    · intro f hf; simp only [List.mem_cons,List.not_mem_nil,or_false] at hf; rcases hf with rfl|rfl <;> trivial
    · intro e
      by_cases hj : 0<j.eval e
      · have h : ¬j.eval e<1 := by omega
        have he : truth lt [j.eval e,1]=false := by
          cases hh:truth lt [j.eval e,1] with
          | false=>rfl
          | true=>exact False.elim (h ((hLt _ _).mp hh))
        exact ⟨lt,[j,.num 1],false,List.mem_cons_of_mem _ List.mem_cons_self,he⟩
      · have he : truth lt [0,j.eval e]=false := by
          cases hh:truth lt [0,j.eval e] with
          | false=>rfl
          | true=>exact False.elim (hj ((hLt _ _).mp hh))
        exact ⟨lt,[.num 0,j],false,List.mem_cons_self,he⟩
  exact .weaken (by simp [Sequent.Sub,A,C]) d

def oraclePrefixInitial (parity : PRSource.GraphParity truth) (lt : Nat) (Q : Formula)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (root u : NTerm) (ρ : Nat→NTerm) :
    Derives B truth [graphAtom pathSingletonPR [root] u] (oraclePrefix lt Q root u ρ) := by
  unfold oraclePrefix
  apply existsIntro (.num 1)
  rw [oraclePrefixAt]
  let S:=graphAtom pathSingletonPR [root] u
  let Γ:=[S]
  change Derives B truth Γ (oraclePrefixRecord lt Q root u (.num 1) ρ)
  have hS : Derives B truth Γ S := hyp List.mem_cons_self
  unfold oraclePrefixRecord
  apply andIntro
  · exact theoremIn (.arithmetic lt [.num 0,.num 1] true (fun _=>(hLt _ _).mpr (show 0<1 from by decide)))
  · apply andIntro
    · apply useSequent [S] (pathSingletonLength parity root u)
      intro q hq; have e:=List.mem_singleton.mp hq; subst q; exact hS
    · apply andIntro
      · apply useSequent [S] (pathSingletonLookup parity root u)
        intro q hq; have e:=List.mem_singleton.mp hq; subst q; exact hS
      · apply oraclePrefixAllIntro
        let j : NTerm:=.var 1
        let z : NTerm:=.var 0
        let P:=Formula.arith lt [.num 0,j] true
        let H:=Formula.arith lt [j,.num 1] true
        let Δ:=oraclePrefixContext lt u (.num 1) Γ
        change Derives B truth Δ _
        apply useSequent [P,H] (impossibleBetweenZeroOne lt hLt j _)
        intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        by_cases e:q=P
        · subst q; exact hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · have h:=hq.resolve_left e; subst q; exact hyp (List.mem_cons_of_mem _ List.mem_cons_self)

/-- A supplied arithmetic witness H forces the designated singleton
root outside the actual ordinary accessibility row, as soon as the
entry predicate is total and valid prefixes meet the fixed Good
constraint. This closes the entire generic forward analytic-tree
argument, independently of the formula-specific local clauses. -/
def oraclePrefixNonmember (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (Good Q H : Formula) (hGood : ∀ n∈Good.free,n=0)
    (hLow : Good.lower i) (hB : B.operator i=relationOperator i (oracleTableRel Good))
    (hi : i<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (entryTotal : ∀ k ρ, StandardProof B truth [oracleEntryTotal Q k ρ])
    (root u : NTerm) (ρ : Nat→NTerm)
    (goodProof : ∀ σ u, Derives B truth [H.subst σ, oraclePrefix lt Q (root.subst σ) u (fun i=>(ρ i).subst σ)]
      (Good.at u)) :
    Derives B truth [H,graphAtom pathSingletonPR [root] u] (.row i u false) := by
  let R:=oracleTableRel Good
  let Bad:=oracleBadTemplate lt Q H root ρ
  have d:=excludeRelationBad i R Bad u hB (oracleTableRelLower _ _ hLow) hi
    (oraclePrefixPersistent parity lt eq Good Q H hGood hLt hEq entryTotal root ρ goodProof)
  rw [oracleBadAt] at d
  let S:=graphAtom pathSingletonPR [root] u
  let P:=oraclePrefix lt Q root u ρ
  let Γ:=[H,S]
  change Derives B truth Γ (.row i u false)
  have hP : Derives B truth Γ P := by
    apply useSequent [S] (oraclePrefixInitial parity lt Q hLt root u ρ)
    intro q hq; have e:=List.mem_singleton.mp hq; subst q; exact hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  apply useSequent [Formula.conj H P] d
  intro q hq; have e:=List.mem_singleton.mp hq; subst q
  exact andIntro (hyp List.mem_cons_self) hP

#print axioms oraclePrefixInitial
#print axioms oraclePrefixNonmember
end ParameterFreeReaders.Buchholz.ID.ND
