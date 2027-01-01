import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeBranchTransportReady
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename graphBody)
open Candidates (useSequent withGraph)
open Candidates.ND (Derives hyp impElim theoremIn existsElim existsIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}
def relativeBranchTotalWith (parity : PRSource.GraphParity truth) (i lt : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (r k : NTerm) (path : StandardProof B truth [pathTotal i lt R k r]) :
    Derives B truth [.row i r false] (branchTotal i lt R r k) := by
  let Bad := Formula.row i r false
  let Γ := [Bad]
  have d : Derives B truth Γ (pathExists i lt R k r) :=
    impElim (theoremIn path) (hyp List.mem_cons_self)
  apply existsElim d
  rw [branchTotalRename _ _ _ hR]
  let r' := r.rename Nat.succ
  let k' := k.rename Nat.succ
  let u : NTerm := .var 0
  let P := pathRecord i lt R k'.succ r' u
  have hs (t : NTerm) : t.succ.rename Nat.succ=(t.rename Nat.succ).succ := by cases t <;> rfl
  change Derives B truth
    (pathRecord i lt R (k.succ.rename Nat.succ) r' u::Γ.map (Formula.rename Nat.succ))
    (branchTotal i lt R r' k')
  rw [hs]
  let Γ' := P::Γ.map (Formula.rename Nat.succ)
  change Derives B truth Γ' (branchTotal i lt R r' k')
  apply withGraph parity pathLookupPR [u,k'] rfl
  simp only [Γ',List.map_cons,graphBody,branchTotalRename _ _ _ hR]
  unfold P
  rw [pathRecordRename _ _ _ hR,hs]
  let r'' := r'.rename Nat.succ
  let k'' := k'.rename Nat.succ
  let u' : NTerm := .var 1
  let x : NTerm := .var 0
  let P' := pathRecord i lt R k''.succ r'' u'
  let L := graphAtom pathLookupPR [u',k''] x
  let Δ := L::P'::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  change Derives B truth Δ (branchTotal i lt R r'' k'')
  apply existsIntro x
  rw [branchValueAt _ _ _ hR]
  exact branchValueIntro i lt R hR r'' k'' x k''.succ u' Δ
    (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (theoremIn (pathLastLt lt hLt k'')) (hyp List.mem_cons_self)


def relativeCellTotalWith (parity : PRSource.GraphParity truth) (i lt : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2)
    (r k : NTerm) (branch : Derives B truth [.row i r false] (branchTotal i lt R r k)) :
    Derives B truth [.row i r false] (tableCellTotal i lt R r k) := by
  apply existsElim branch
  rw [tableCellTotalRename _ _ _ hR]
  let r':=r.rename Nat.succ
  let k':=k.rename Nat.succ
  let V:=branchValue i lt R r' k' (.var 0)
  let Γ:=[V,.row i r' false]
  change Derives B truth Γ (tableCellTotal i lt R r' k')
  apply withGraph parity pathLookupPR [.var 0,k'] rfl
  simp only [Γ,List.map_cons,List.map_nil,graphBody,tableCellTotalRename _ _ _ hR]
  unfold V
  rw [branchValueRename _ _ _ hR]
  let r'' := r'.rename Nat.succ
  let k'' := k'.rename Nat.succ
  let V' := branchValue i lt R r'' k'' (.var 1)
  let G:=graphAtom pathLookupPR [.var 1,k''] (.var 0)
  let Δ:=[G,V',.row i r'' false]
  change Derives B truth Δ (tableCellTotal i lt R r'' k'')
  unfold tableCellTotal
  apply existsIntro (.var 0)
  rw [Formula.at,tableCellSubst _ _ _ hR,shiftCancel,shiftCancel]
  exact tableCellIntro i lt R hR r'' k'' (.var 0) (.var 1) Δ
    (hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (hyp List.mem_cons_self)


theorem relativeBranchTotalWithExact (parity : PRSource.GraphParity truth) (i j lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r k : NTerm) :
    relativeBranchTotalWith parity i lt R hR hLt r k
      (relativePathTotal (B:=B) parity i j lt eq R hR hB hi hN hj hLt hEq k r)=
      relativeBranchTotal parity i j lt eq R hR hB hi hN hj hLt hEq r k := by rfl

theorem relativeCellTotalWithExact (parity : PRSource.GraphParity truth) (i j lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hB : B.operator i=relationOperator i R) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r k : NTerm) :
    relativeCellTotalWith parity i lt R hR r k
      (relativeBranchTotal (B:=B) parity i j lt eq R hR hB hi hN hj hLt hEq r k)=
      relativeCellTotal parity i j lt eq R hR hB hi hN hj hLt hEq r k := by rfl
end ParameterFreeReaders.Buchholz.ID.ND
