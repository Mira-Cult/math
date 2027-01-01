import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyReverseBuilders
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeTableBaseReady
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
variable {B : Bank} {history : PR 2} {op : PR 3}
def relativeCellTotalFromBranchR (parity : PRSource.GraphParity (runtimeTruth history op)) (i : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2)
    (r k : NTerm) (branch : ReadyProof.D B history op [.row i r false] (branchTotal i ltSymbol R r k)) :
    ReadyProof.D B history op [.row i r false] (tableCellTotal i ltSymbol R r k) := by
  apply ReadyProof.existsElim branch
  rw [tableCellTotalRename _ _ _ hR]
  let r':=r.rename Nat.succ
  let k':=k.rename Nat.succ
  let V:=branchValue i ltSymbol R r' k' (.var 0)
  let Γ:=[V,.row i r' false]
  change ReadyProof.D B history op Γ (tableCellTotal i ltSymbol R r' k')
  apply withGraphR parity pathLookupPR [.var 0,k'] rfl
  simp only [Γ,List.map_cons,List.map_nil,graphBody,tableCellTotalRename _ _ _ hR]
  unfold V
  rw [branchValueRename _ _ _ hR]
  let r'' := r'.rename Nat.succ
  let k'' := k'.rename Nat.succ
  let V' := branchValue i ltSymbol R r'' k'' (.var 1)
  let G:=graphAtom pathLookupPR [.var 1,k''] (.var 0)
  let Δ:=[G,V',.row i r'' false]
  change ReadyProof.D B history op Δ (tableCellTotal i ltSymbol R r'' k'')
  unfold tableCellTotal
  apply ReadyProof.existsIntro (.var 0)
  rw [Formula.at,tableCellSubst _ _ _ hR,shiftCancel,shiftCancel]
  let hv : ReadyProof.D B history op Δ V' := ReadyProof.hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  let hg : ReadyProof.D B history op Δ G := ReadyProof.hyp List.mem_cons_self
  exact ⟨tableCellIntro i ltSymbol R hR r'' k'' (.var 0) (.var 1) Δ hv.val hg.val,by apply tableCellIntro_ready <;> first | exact hv.property | exact hg.property⟩



#print axioms relativeCellTotalFromBranchR
end ParameterFreeReaders.Buchholz.ID.ND
