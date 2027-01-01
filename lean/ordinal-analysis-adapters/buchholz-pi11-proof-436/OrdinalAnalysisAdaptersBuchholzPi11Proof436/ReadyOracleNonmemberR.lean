import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOraclePersistentR
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B:Bank}
def oraclePrefixInitialR (history : PR 2) (op : PR 3) (parity : PRSource.GraphParity (runtimeTruth history op)) (Q : Formula)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (root u : NTerm) (ρ : Nat→NTerm) :
    ReadyProof.D B history op [graphAtom pathSingletonPR [root] u] (oraclePrefix ltSymbol Q root u ρ) := by
  unfold oraclePrefix
  apply ReadyProof.existsIntro (.num 1)
  rw [oraclePrefixAt]
  let S:=graphAtom pathSingletonPR [root] u
  let Γ:=[S]
  change ReadyProof.D B history op Γ (oraclePrefixRecord ltSymbol Q root u (.num 1) ρ)
  have hS : ReadyProof.D B history op Γ S := ReadyProof.hyp List.mem_cons_self
  unfold oraclePrefixRecord
  apply ReadyProof.andIntro
  · exact ReadyProof.theoremIn (ReadyProof.arithmetic ltSymbol [.num 0,.num 1] true (fun _=>(hLt _ _).mpr (show 0<1 from by decide)) (positiveOnePRA history op))
  · apply ReadyProof.andIntro
    · apply ReadyProof.useSequent [S] (wrapS (pathSingletonLength parity root u) (PRAReady.pathSingletonLength parity root u))
      intro q hq; have e:=List.mem_singleton.mp hq; subst q; exact hS
    · apply ReadyProof.andIntro
      · apply ReadyProof.useSequent [S] (wrapS (pathSingletonLookup parity root u) (PRAReady.pathSingletonLookup parity root u))
        intro q hq; have e:=List.mem_singleton.mp hq; subst q; exact hS
      · apply prefixAllIntroR history op Q u (.num 1) ρ Γ
        let j : NTerm:=.var 1
        let z : NTerm:=.var 0
        let P:=Formula.arith ltSymbol [.num 0,j] true
        let H:=Formula.arith ltSymbol [j,.num 1] true
        let Δ:=oraclePrefixContext ltSymbol u (.num 1) Γ
        change ReadyProof.D B history op Δ _
        apply ReadyProof.useSequent [P,H] (wrapS (impossibleBetweenZeroOne ltSymbol hLt j _) (PRAReady.impossibleBetweenZeroOne hLt j _))
        intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        by_cases e:q=P
        · subst q; exact ReadyProof.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · have h:=hq.resolve_left e; subst q; exact ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)

/-- A supplied arithmetic witness H forces the designated singleton
root outside the actual ordinary accessibility row, as soon as the
entry predicate is total and valid prefixes meet the fixed Good
constraint. This closes the entire generic forward analytic-tree
argument, independently of the formula-specific local clauses. -/
def oraclePrefixNonmemberR (history : PR 2) (op : PR 3) (parity : PRSource.GraphParity (runtimeTruth history op)) (i : Nat)
    (Good Q H : Formula) (hGood : ∀ n∈Good.free,n=0)
    (hLow : Good.lower i) (hB : B.operator i=relationOperator i (oracleTableRel Good))
    (hi : i<B.operators.length)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (entryTotal : ∀ k ρ, ReadyProof.S B history op [oracleEntryTotal Q k ρ])
    (root u : NTerm) (ρ : Nat→NTerm)
    (goodProof : ∀ σ u, ReadyProof.D B history op [H.subst σ, oraclePrefix ltSymbol Q (root.subst σ) u (fun i=>(ρ i).subst σ)]
      (Good.at u)) :
    ReadyProof.D B history op [H,graphAtom pathSingletonPR [root] u] (.row i u false) := by
  let R:=oracleTableRel Good
  let Bad:=oracleBadTemplate ltSymbol Q H root ρ
  have d:=excludeRelationBadR history op i R Bad u hB (oracleTableRelLower _ _ hLow) hi
    (oraclePrefixPersistentR history op parity Good Q H hGood hLt hEq entryTotal root ρ goodProof)
  rw [oracleBadAt] at d
  let S:=graphAtom pathSingletonPR [root] u
  let P:=oraclePrefix ltSymbol Q root u ρ
  let Γ:=[H,S]
  change ReadyProof.D B history op Γ (.row i u false)
  have hP : ReadyProof.D B history op Γ P := by
    apply ReadyProof.useSequent [S] (oraclePrefixInitialR history op parity Q hLt root u ρ)
    intro q hq; have e:=List.mem_singleton.mp hq; subst q; exact ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  apply ReadyProof.useSequent [Formula.conj H P] d
  intro q hq; have e:=List.mem_singleton.mp hq; subst q
  exact ReadyProof.andIntro (ReadyProof.hyp List.mem_cons_self) hP


#print axioms oraclePrefixInitialR
#print axioms oraclePrefixNonmemberR
end ParameterFreeReaders.Buchholz.ID.ND
