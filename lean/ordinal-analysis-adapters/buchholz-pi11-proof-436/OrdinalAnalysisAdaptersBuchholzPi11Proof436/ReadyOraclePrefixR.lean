import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ParameterFreeReaders.PackedWords (lengthPR)
open ReadyProof
variable {B:Bank}

def prefixAllElimR (history:PR 2)(op:PR 3)(Q:Formula)(u n j z:NTerm)(ρ:Nat→NTerm)(Γ:Sequent)
    (d:ReadyProof.D B history op Γ (oraclePrefixAll ltSymbol Q u n ρ))
    (h₀:ReadyProof.D B history op Γ (.arith ltSymbol [.num 0,j] true))
    (hj:ReadyProof.D B history op Γ (.arith ltSymbol [j,n] true))
    (hz:ReadyProof.D B history op Γ (graphAtom pathLookupPR [u,j] z)):
    ReadyProof.D B history op Γ (inst2 Q z j ρ) :=
  ⟨oraclePrefixAllElim ltSymbol Q u n j z ρ Γ d.val h₀.val hj.val hz.val,
    oraclePrefixAllElim_ready history op Q u n j z ρ Γ d.val h₀.val hj.val hz.val d.property h₀.property hj.property hz.property⟩

def prefixAllIntroR (history:PR 2)(op:PR 3)(Q:Formula)(u n:NTerm)(ρ:Nat→NTerm)(Γ:Sequent)
    (d:ReadyProof.D B history op (oraclePrefixContext ltSymbol u n Γ) (inst2 Q (.var 0) (.var 1) (shiftAssignment (shiftAssignment ρ)))):
    ReadyProof.D B history op Γ (oraclePrefixAll ltSymbol Q u n ρ) :=
  ⟨oraclePrefixAllIntro ltSymbol Q u n ρ Γ d.val,
    oraclePrefixAllIntro_ready history op Q u n ρ Γ d.val d.property⟩
def oraclePrefixStepBodyR (history : PR 2) (op : PR 3) (parity : PRSource.GraphParity (runtimeTruth history op)) (Q : Formula)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (u n a v j z : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (old : ReadyProof.D B history op Γ (oraclePrefixAll ltSymbol Q u n ρ))
    (len : ReadyProof.D B history op Γ (graphAtom lengthPR [u] n))
    (append : ReadyProof.D B history op Γ (graphAtom pathExtendPR [u,a] v))
    (entry : ReadyProof.D B history op Γ (inst2 Q a n ρ))
    (h₀ : ReadyProof.D B history op Γ (.arith ltSymbol [.num 0,j] true))
    (hj : ReadyProof.D B history op Γ (.arith ltSymbol [j,n.succ] true))
    (hz : ReadyProof.D B history op Γ (graphAtom pathLookupPR [v,j] z)) :
    ReadyProof.D B history op Γ (inst2 Q z j ρ) := by
  let H:=Formula.arith ltSymbol [j,n] true
  let D:=graphAtom lengthPR [u] n
  let A:=graphAtom pathExtendPR [u,a] v
  let L:=graphAtom pathLookupPR [v,j] z
  let P:=Formula.arith ltSymbol [j,n.succ] true
  have inc (q C : Formula) (d : ReadyProof.D B history op Γ q) : ReadyProof.D B history op (C::Γ) q :=
    ReadyProof.weaken (by intro b hb; exact List.mem_cons_of_mem _ hb) d
  apply ReadyProof.orElim (ReadyProof.em Γ H)
  · let Δ:=H::Γ
    have hh : ReadyProof.D B history op Δ H := ReadyProof.hyp List.mem_cons_self
    have hL : ReadyProof.D B history op Δ (graphAtom pathLookupPR [u,j] z) := by
      apply ReadyProof.useSequent [D,A,L,H] (wrapS (pathLookupStepOld parity ltSymbol hLt u a v n j z) (PRAReady.pathLookupStepOld parity hLt u a v n j z))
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
    exact prefixAllElimR history op Q u n j z ρ Δ (inc _ _ old) (inc _ _ h₀) hh hL
  · let Δ:=H.neg::Γ
    let E:=Formula.arith eqSymbol [j,n] true
    have he : ReadyProof.D B history op Δ E := by
      apply ReadyProof.useSequent [P,H.neg] (wrapS (ltNextEqual ltSymbol eqSymbol hLt hEq j n) (PRAReady.ltNextEqual hLt hEq j n))
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e:q=P
      · subst q; exact inc _ _ hj
      · have h:=hq.resolve_left e; subst q; exact ReadyProof.hyp List.mem_cons_self
    let M:=graphAtom pathLookupPR [v,n] z
    have hm : ReadyProof.D B history op Δ M := by
      apply ReadyProof.useSequent [L,E] (wrapS (lookupTransportIndex parity eqSymbol hEq v j n z) (PRAReady.lookupTransportIndex parity hEq v j n z))
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e:q=L
      · subst q; exact inc _ _ hz
      · have h:=hq.resolve_left e; subst q; exact he
    let F:=Formula.arith eqSymbol [z,a] true
    have hf : ReadyProof.D B history op Δ F := by
      apply ReadyProof.useSequent [D,A,M] (wrapS (pathLookupStepLast parity eqSymbol hEq u a v n z) (PRAReady.pathLookupStepLast parity hEq u a v n z))
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e:q=D
      · subst q; exact inc _ _ len
      · have h:=hq.resolve_left e
        by_cases e':q=A
        · subst q; exact inc _ _ append
        · have h':=h.resolve_left e'; subst q; exact hm
    let F':=Formula.arith eqSymbol [a,z] true
    have hf' : ReadyProof.D B history op Δ F' := by
      apply ReadyProof.useSequent [F] (wrapS (eqSymClause eqSymbol hEq a z) (PRAReady.eqSymClause hEq a z))
      intro q hq; have e:=List.mem_singleton.mp hq; subst q; exact hf
    let C:=inst2 Q a n ρ
    have hZ : ReadyProof.D B history op Δ (inst2 Q z n ρ) := by
      apply ReadyProof.useSequent [C,F'] (wrapS (entryTransportValue eqSymbol hEq Q a z n ρ) (entryTransportValue_ready history op hEq Q a z n ρ))
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e:q=C
      · subst q; exact inc _ _ entry
      · have h:=hq.resolve_left e; subst q; exact hf'
    let E':=Formula.arith eqSymbol [n,j] true
    have he' : ReadyProof.D B history op Δ E' := by
      apply ReadyProof.useSequent [E] (wrapS (eqSymClause eqSymbol hEq n j) (PRAReady.eqSymClause hEq n j))
      intro q hq; have e:=List.mem_singleton.mp hq; subst q; exact he
    let Z:=inst2 Q z n ρ
    apply ReadyProof.useSequent [Z,E'] (wrapS (entryTransportIndex eqSymbol hEq Q z n j ρ) (entryTransportIndex_ready history op hEq Q z n j ρ))
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases e:q=Z
    · subst q; exact hZ
    · have h:=hq.resolve_left e; subst q; exact he'


#print axioms oraclePrefixStepBodyR
end ParameterFreeReaders.Buchholz.ID.ND
