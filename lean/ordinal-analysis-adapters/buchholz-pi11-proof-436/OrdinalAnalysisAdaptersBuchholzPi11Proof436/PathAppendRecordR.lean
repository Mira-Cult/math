import OrdinalAnalysisAdaptersBuchholzPi11Proof436.AppendEdgeChecksR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProofArithmetic
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge PRSource
open Candidates (runtimeTruth ltSymbol eqSymbol)
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B : Bank}
def pathAppendRecordR (history : PR 2) (op : PR 3)
    (parity : GraphParity (runtimeTruth history op)) (i : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (r u a b v k : NTerm) :
    ReadyProof.D B history op [pathRecord i ltSymbol R k.succ r u,graphAtom pathExtendPR [u,a] v,
      graphAtom pathLookupPR [u,k] b,minRelBad i ltSymbol R a b]
      (pathRecord i ltSymbol R k.succ.succ r v) := by
  let P := pathRecord i ltSymbol R k.succ r u
  let G := graphAtom pathExtendPR [u,a] v
  let Last := graphAtom pathLookupPR [u,k] b
  let M := minRelBad i ltSymbol R a b
  let Γ := [P,G,Last,M]
  let L := graphAtom lengthPR [u] k.succ
  let Root := graphAtom pathLookupPR [u,.num 0] r
  let Nodes := nodeChecks i ltSymbol k.succ u
  let Edges := edgeChecks i ltSymbol R k.succ u
  have hP : ReadyProof.D B history op Γ (.conj L (.conj Root (.conj Nodes Edges))) := ReadyProof.hyp List.mem_cons_self
  have hL := ReadyProof.andLeft hP
  have hRoot := ReadyProof.andLeft (ReadyProof.andRight hP)
  have hNodes := ReadyProof.andLeft (ReadyProof.andRight (ReadyProof.andRight hP))
  have hEdges := ReadyProof.andRight (ReadyProof.andRight (ReadyProof.andRight hP))
  have hG : ReadyProof.D B history op Γ G := ReadyProof.hyp (by simp [Γ])
  have hM : ReadyProof.D B history op Γ M := ReadyProof.hyp (by simp [Γ])
  let Bad := Formula.row i a false
  have hBad : ReadyProof.D B history op Γ Bad := by
    have d := ReadyProof.andRight hM
    unfold badRelAt at d
    exact ReadyProof.andRight d
  have hL' : ReadyProof.D B history op Γ (graphAtom lengthPR [v] k.succ.succ) := by
    apply ReadyProof.useSequent [L,G] (ReadyProof.wrapS (pathLengthStep parity u a v k.succ)
      (Candidates.PRAReady.pathLengthStep parity _ _ _ _))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=L
    · subst z; exact hL
    · have e:=hz.resolve_left he; subst z; exact hG
  let E := Formula.arith ltSymbol [.num 0,k.succ] true
  have hRoot' : ReadyProof.D B history op Γ (graphAtom pathLookupPR [v,.num 0] r) := by
    apply ReadyProof.useSequent [L,G,Root,E] (ReadyProof.wrapS (pathLookupStepForward parity ltSymbol hLt u a v k.succ (.num 0) r)
      (Candidates.PRAReady.pathLookupStepForward parity hLt _ _ _ _ _ _))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=L
    · subst z; exact hL
    · have h:=hz.resolve_left he
      by_cases he' : z=G
      · subst z; exact hG
      · have h':=h.resolve_left he'
        by_cases he'' : z=Root
        · subst z; exact hRoot
        · have e:=h'.resolve_left he''; subst z
          exact ReadyProof.theoremIn (ReadyProof.wrapS (pathLengthPos ltSymbol hLt k) (Candidates.PRAReady.pathLengthPos hLt k))
  have hNodes' : ReadyProof.D B history op Γ (nodeChecks i ltSymbol k.succ.succ v) := by
    apply ReadyProof.useSequent [Nodes,L,G,Bad] (ReadyProof.wrapS (appendNodeChecks parity i ltSymbol eqSymbol hLt hEq u a v k.succ)
      (appendNodeChecks_ready history op parity i hLt hEq u a v k.succ))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=Nodes
    · subst z; exact hNodes
    · have h:=hz.resolve_left he
      by_cases he' : z=L
      · subst z; exact hL
      · have h':=h.resolve_left he'
        by_cases he'' : z=G
        · subst z; exact hG
        · have e:=h'.resolve_left he''; subst z; exact hBad
  have hEdges' : ReadyProof.D B history op Γ (edgeChecks i ltSymbol R k.succ.succ v) := by
    apply ReadyProof.useSequent [Edges,L,G,Last,M] (appendEdgeChecksR history op parity i R hR hLt hEq u a b v k)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=Edges
    · subst z; exact hEdges
    · have h:=hz.resolve_left he
      by_cases he' : z=L
      · subst z; exact hL
      · have h':=h.resolve_left he'
        exact ReadyProof.hyp (by simp only [Γ,List.mem_cons]; grind)
  exact ReadyProof.andIntro hL' (ReadyProof.andIntro hRoot' (ReadyProof.andIntro hNodes' hEdges'))
#print axioms pathAppendRecordR
end ParameterFreeReaders.Buchholz.ID.ND
