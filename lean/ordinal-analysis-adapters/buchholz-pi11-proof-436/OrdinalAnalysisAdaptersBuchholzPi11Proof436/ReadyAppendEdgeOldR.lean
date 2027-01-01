import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProof
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.AppendEdgeSplit
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeReadinessBase
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge PRSource
open Candidates (runtimeTruth ltSymbol eqSymbol)
open ReadyProof
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B : Bank} {history : PR 2} {op : PR 3}
def appendEdgeOldR (parity : GraphParity (runtimeTruth history op)) (i : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (u' a' b' v' k' : NTerm) :
    ReadyProof.D B history op (.arith ltSymbol [(.var 2 : NTerm).succ,k'.succ] true::
      appendEdgeContext i ltSymbol R u' a' b' v' k') (minRelBad i ltSymbol R (.var 0) (.var 1)) := by
  let n' := k'.succ
  let L := graphAtom lengthPR [u'] n'
  let G := graphAtom pathExtendPR [u',a'] v'
  let X := edgeChecks i ltSymbol R n' u'
  let Last := graphAtom pathLookupPR [u',k'] b'
  let New := minRelBad i ltSymbol R a' b'
  let J := Formula.arith ltSymbol [(.var 2 : NTerm).succ,n'.succ] true
  let Qx := graphAtom pathLookupPR [v',.var 2] (.var 1)
  let Qy := graphAtom pathLookupPR [v',(.var 2 : NTerm).succ] (.var 0)
  let Γ : Sequent := [Qy,Qx,J,X,L,G,Last,New]
  let K := Formula.arith ltSymbol [(.var 2 : NTerm).succ,n'] true
  let Δ := K::Γ
  change ReadyProof.D B history op Δ (minRelBad i ltSymbol R (.var 0) (.var 1))
  have hK' : ReadyProof.D B history op Δ (.arith ltSymbol [.var 2,n'] true) := by
    apply ReadyProof.useSequent [K] (wrapS (ltSuccDrop ltSymbol hLt (.var 2) n') (Candidates.PRAReady.ltSuccDrop hLt _ _))
    intro z hz; have he:=List.mem_singleton.mp hz; subst z; exact ReadyProof.hyp List.mem_cons_self
  have hX : ReadyProof.D B history op Δ X := ReadyProof.hyp (by simp [Δ,Γ])
  let K' := Formula.arith ltSymbol [.var 2,n'] true
  have hx : ReadyProof.D B history op Δ (graphAtom pathLookupPR [u',.var 2] (.var 1)) := by
    apply ReadyProof.useSequent [L,G,Qx,K'] (wrapS (pathLookupStepOld parity ltSymbol hLt u' a' v' n' (.var 2) (.var 1))
      (Candidates.PRAReady.pathLookupStepOld parity hLt u' a' v' n' (.var 2) (.var 1)))
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=K'
    · subst z; exact hK'
    · have h : z=L ∨ z=G ∨ z=Qx := by grind
      exact ReadyProof.hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
  have hy : ReadyProof.D B history op Δ (graphAtom pathLookupPR [u',(.var 2 : NTerm).succ] (.var 0)) := by
    apply ReadyProof.useSequent [L,G,Qy,K] (wrapS (pathLookupStepOld parity ltSymbol hLt u' a' v' n' (NTerm.var 2).succ (.var 0))
      (Candidates.PRAReady.pathLookupStepOld parity hLt u' a' v' n' (NTerm.var 2).succ (.var 0)))
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    exact ReadyProof.hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
  let hK : ReadyProof.D B history op Δ K := ReadyProof.hyp List.mem_cons_self
  exact wrap (edgeCheckElim i ltSymbol R hR n' u' (.var 2) (.var 1) (.var 0) Δ hX.val hK.val hx.val hy.val)
    (edgeCheckElim_ready history op i R hR n' u' (.var 2) (.var 1) (.var 0) Δ hX.val hK.val hx.val hy.val
      hX.property hK.property hx.property hy.property)
#print axioms appendEdgeOldR
end ParameterFreeReaders.Buchholz.ID.ND
