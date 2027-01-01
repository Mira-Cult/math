import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleGrowR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleClauseLogicR
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B:Bank}
def prefixCellCorrectR (history : PR 2) (op : PR 3) (parity : PRSource.GraphParity (runtimeTruth history op)) (Q : Formula)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (root u n k z : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (P : ReadyProof.D B history op Γ (oraclePrefixRecord ltSymbol Q root u n ρ))
    (hk : ReadyProof.D B history op Γ (.arith ltSymbol [k,n] true))
    (hz : ReadyProof.D B history op Γ (graphAtom pathLookupPR [u,k] z)) :
    ReadyProof.D B history op Γ (entryCorrect ltSymbol eqSymbol Q root k z ρ) := by
  let E:=Formula.arith eqSymbol [k,.num 0] true
  let L:=graphAtom pathLookupPR [u,k] z
  let C:=Formula.arith ltSymbol [.num 0,k] true
  let R:=graphAtom pathLookupPR [u,.num 0] root
  let L₀:=graphAtom pathLookupPR [u,.num 0] z
  have inc (p H : Formula) (d : ReadyProof.D B history op Γ p) : ReadyProof.D B history op (H::Γ) p :=
    ReadyProof.weaken (by intro q hq; exact List.mem_cons_of_mem _ hq) d
  unfold entryCorrect
  apply ReadyProof.orElim (ReadyProof.em Γ E)
  · let Δ:=E::Γ
    have he : ReadyProof.D B history op Δ E := ReadyProof.hyp List.mem_cons_self
    have hL : ReadyProof.D B history op Δ L₀ := by
      apply ReadyProof.useSequent [L,E] (wrapS (lookupTransportIndex parity eqSymbol hEq u k (.num 0) z) (PRAReady.lookupTransportIndex parity hEq u k (.num 0) z))
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases h:q=L
      · subst q; exact inc _ _ hz
      · have e:=hq.resolve_left h; subst q; exact he
    have hR : ReadyProof.D B history op Δ R := ReadyProof.andLeft (ReadyProof.andRight (ReadyProof.andRight (inc _ _ P)))
    apply ReadyProof.orLeft
    apply ReadyProof.andIntro he
    apply ReadyProof.useSequent [L₀,R] (wrapS (graphFunctional parity eqSymbol hEq pathLookupPR [u,.num 0] rfl z root) (PRAReady.graphFunctional parity hEq pathLookupPR [u,.num 0] rfl z root))
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases h:q=L₀
    · subst q; exact hL
    · have e:=hq.resolve_left h; subst q; exact hR
  · let Δ:=E.neg::Γ
    have hC : ReadyProof.D B history op Δ C := by
      apply ReadyProof.useSequent [E.neg] (wrapS (nonzeroIsPos ltSymbol eqSymbol hLt hEq k) (PRAReady.nonzeroIsPos hLt hEq k))
      intro q hq; have h:=List.mem_singleton.mp hq; subst q; exact ReadyProof.hyp List.mem_cons_self
    apply ReadyProof.orRight
    exact ReadyProof.andIntro hC (prefixAllElimR history op Q u n k z ρ Δ
      (ReadyProof.andRight (ReadyProof.andRight (ReadyProof.andRight (inc _ _ P)))) hC (inc _ _ hk) (inc _ _ hz))


#print axioms prefixCellCorrectR
end ParameterFreeReaders.Buchholz.ID.ND
