import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProofArithmetic
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeReadinessBase
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge PRSource
open Candidates (runtimeTruth ltSymbol eqSymbol)
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B : Bank}
def pathSingletonRecordR (history : PR 2) (op : PR 3) (parity : GraphParity (runtimeTruth history op)) (i : Nat)
    (R : Formula) (_hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (r u : NTerm) :
    ReadyProof.D B history op [.row i r false,graphAtom pathSingletonPR [r] u]
      (pathRecord i ltSymbol R (.num 1) r u) := by
  let G := graphAtom pathSingletonPR [r] u
  let Bad := Formula.row i r false
  let Γ := [Bad,G]
  have hL : ReadyProof.D B history op Γ (graphAtom lengthPR [u] (.num 1)) := by
    apply ReadyProof.useSequent [G] (ReadyProof.wrapS (pathSingletonLength parity r u) (Candidates.PRAReady.pathSingletonLength parity r u))
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact ReadyProof.hyp (by simp [Γ])
  have hR : ReadyProof.D B history op Γ (graphAtom pathLookupPR [u,.num 0] r) := by
    apply ReadyProof.useSequent [G] (ReadyProof.wrapS (pathSingletonLookup parity r u) (Candidates.PRAReady.pathSingletonLookup parity r u))
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact ReadyProof.hyp (by simp [Γ])
  have hNodes : ReadyProof.D B history op Γ (nodeChecks i ltSymbol (.num 1) u) := by
    apply ReadyProof.allIntro
    apply ReadyProof.allIntro
    apply ReadyProof.impIntro
    apply ReadyProof.impIntro
    simp only [Γ,Bad,G,List.map_cons,List.map_nil,Formula.rename,graphRename]
    let r' := shiftT2 r
    let u' := shiftT2 u
    let G' := graphAtom pathSingletonPR [r'] u'
    let Bad' := Formula.row i r' false
    let L := Formula.arith ltSymbol [.var 1,.num 1] true
    let Q := graphAtom pathLookupPR [u',.var 1] (.var 0)
    let Δ := [Q,L,Bad',G']
    change ReadyProof.D B history op Δ (.row i (.var 0) false)
    have he : ReadyProof.D B history op Δ (.arith eqSymbol [.var 1,.num 0] true) := by
      apply ReadyProof.useSequent [L] (ReadyProof.wrapS (lessOneEqZero ltSymbol eqSymbol hLt hEq (.var 1)) (Candidates.PRAReady.lessOneEqZero hLt hEq (.var 1)))
      intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact ReadyProof.hyp (by simp [Δ])
    let E := Formula.arith eqSymbol [.var 1,.num 0] true
    let Q' := graphAtom pathLookupPR [u',.num 0] (.var 0)
    have hQ : ReadyProof.D B history op Δ Q' := by
      apply ReadyProof.useSequent [Q,E] (ReadyProof.wrapS (lookupEqIndex parity eqSymbol hEq u' (.var 1) (.num 0) (.var 0)) (Candidates.PRAReady.lookupEqIndex parity hEq _ _ _ _))
      intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      by_cases h : z=Q
      · subst z; exact ReadyProof.hyp List.mem_cons_self
      · have e:=hz.resolve_left h; subst z; exact he
    let Root := graphAtom pathLookupPR [u',.num 0] r'
    have hr : ReadyProof.D B history op Δ Root := by
      apply ReadyProof.useSequent [G'] (ReadyProof.wrapS (pathSingletonLookup parity r' u') (Candidates.PRAReady.pathSingletonLookup parity r' u'))
      intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact ReadyProof.hyp (by simp [Δ])
    let E' := Formula.arith eqSymbol [.var 0,r'] true
    have hEqR : ReadyProof.D B history op Δ E' := by
      apply ReadyProof.useSequent [Q',Root] (ReadyProof.wrapS (graphFunctional parity eqSymbol hEq pathLookupPR [u',.num 0] rfl (.var 0) r') (Candidates.PRAReady.graphFunctional parity hEq pathLookupPR [u',.num 0] rfl (.var 0) r'))
      intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      by_cases h : z=Q'
      · subst z; exact hQ
      · have e:=hz.resolve_left h; subst z; exact hr
    apply ReadyProof.useSequent [Bad',E'] (ReadyProof.wrapS (rowNegEqRev i eqSymbol hEq r' (.var 0)) (rowNegEqRev_ready history op i hEq r' (.var 0)))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases h : z=Bad'
    · subst z; exact ReadyProof.hyp (by simp [Δ])
    · have e:=hz.resolve_left h; subst z; exact hEqR
  have hEdges : ReadyProof.D B history op Γ (edgeChecks i ltSymbol R (.num 1) u) := by
    apply ReadyProof.allIntro
    apply ReadyProof.allIntro
    apply ReadyProof.allIntro
    apply ReadyProof.impIntro
    apply ReadyProof.impIntro
    apply ReadyProof.impIntro
    apply ReadyProof.contradiction (p:=.arith ltSymbol [(.var 2 : NTerm).succ,.num 1] true)
    · exact ReadyProof.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact ReadyProof.theoremIn (ReadyProof.wrapS (succNotLessOne ltSymbol hLt (.var 2)) (Candidates.PRAReady.succNotLessOne hLt (.var 2)))
  exact ReadyProof.andIntro hL (ReadyProof.andIntro hR (ReadyProof.andIntro hNodes hEdges))


def pathTotalZeroR (history : PR 2) (op : PR 3) (parity : GraphParity (runtimeTruth history op)) (i : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (r : NTerm) :
    ReadyProof.S B history op [pathTotal i ltSymbol R (.num 0) r] := by
  change ReadyProof.D B history op [] (Candidates.ND.imp (.row i r false) (pathExists i ltSymbol R (.num 0) r))
  apply ReadyProof.impIntro
  apply ReadyProof.withGraph parity pathSingletonPR [r] rfl
  simp only [List.map_cons,List.map_nil,Formula.rename,graphBody,pathExistsRename _ _ _ hR]
  let r' := r.rename Nat.succ
  let G := graphAtom pathSingletonPR [r'] (.var 0)
  let Bad := Formula.row i r' false
  let Γ := [G,Bad]
  change ReadyProof.D B history op Γ (pathExists i ltSymbol R (.num 0) r')
  apply ReadyProof.existsIntro (.var 0)
  rw [pathExistsAt _ _ _ hR]
  apply ReadyProof.useSequent [Bad,G] (pathSingletonRecordR history op parity i R hR hLt hEq r' (.var 0))
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  exact ReadyProof.hyp (by simp only [Γ,List.mem_cons]; grind)


#print axioms pathTotalZeroR
end ParameterFreeReaders.Buchholz.ID.ND
