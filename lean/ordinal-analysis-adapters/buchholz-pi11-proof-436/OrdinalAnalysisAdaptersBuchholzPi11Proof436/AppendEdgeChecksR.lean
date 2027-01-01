import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyAppendEdgeOldR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyAppendEdgeNewR
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge PRSource
open Candidates (runtimeTruth ltSymbol eqSymbol)
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B : Bank}
def appendEdgeChecksR (history : PR 2) (op : PR 3)
    (parity : GraphParity (runtimeTruth history op)) (i : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (u a b v k : NTerm) :
    ReadyProof.D B history op [edgeChecks i ltSymbol R k.succ u,graphAtom lengthPR [u] k.succ,
      graphAtom pathExtendPR [u,a] v,graphAtom pathLookupPR [u,k] b,minRelBad i ltSymbol R a b]
      (edgeChecks i ltSymbol R k.succ.succ v) := by
  apply ReadyProof.allIntro
  apply ReadyProof.allIntro
  apply ReadyProof.allIntro
  apply ReadyProof.impIntro
  apply ReadyProof.impIntro
  apply ReadyProof.impIntro
  simp only [List.map_cons,List.map_nil,edgeChecksRename _ _ _ hR,graphRename,minRelBadRename _ _ _ hR]
  let u' := shiftT3 u
  let a' := shiftT3 a
  let b' := shiftT3 b
  let v' := shiftT3 v
  let k' := shiftT3 k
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
  have hs (x : NTerm) : shiftT3 x.succ=(shiftT3 x).succ := by cases x <;> rfl
  rw [hs,hs]
  change ReadyProof.D B history op [Qy,Qx,J,edgeChecks i ltSymbol R (shiftT3 k.succ) u',graphAtom lengthPR [u'] (shiftT3 k.succ),G,Last,New] _
  rw [hs]
  change ReadyProof.D B history op Γ (minRelBad i ltSymbol R (.var 0) (.var 1))
  have hSplit : ReadyProof.D B history op Γ (.disj (.arith ltSymbol [(.var 2 : NTerm).succ,n'] true)
      (.arith eqSymbol [(.var 2 : NTerm).succ,n'] true)) := by
    apply ReadyProof.useSequent [J] (ReadyProof.wrapS (ltStepSplit ltSymbol eqSymbol hLt hEq (.var 2 : NTerm).succ n')
      (Candidates.PRAReady.ltStepSplit hLt hEq _ _))
    intro z hz; have he:=List.mem_singleton.mp hz; subst z; exact ReadyProof.hyp (by simp [Γ])
  exact ReadyProof.orElim hSplit (appendEdgeOldR parity i R hR hLt u' a' b' v' k')
    (appendEdgeNewR history op parity i R hR hLt hEq u' a' b' v' k')
#print axioms appendEdgeChecksR
end ParameterFreeReaders.Buchholz.ID.ND
