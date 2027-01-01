import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProofArithmetic
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.AppendEdgeSplit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B:Bank}
def appendEdgeNewR (history:PR 2)(op:PR 3)(parity:PRSource.GraphParity (runtimeTruth history op)) (i : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (u' a' b' v' k' : NTerm) :
    ReadyProof.D B history op (.arith eqSymbol [(.var 2 : NTerm).succ,k'.succ] true::appendEdgeContext i ltSymbol R u' a' b' v' k')
      (minRelBad i ltSymbol R (.var 0) (.var 1)) := by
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
  let K := Formula.arith eqSymbol [(.var 2 : NTerm).succ,n'] true
  let Δ := K::Γ
  change ReadyProof.D B history op Δ (minRelBad i ltSymbol R (.var 0) (.var 1))
  let E := Formula.arith eqSymbol [.var 2,k'] true
  have hE : ReadyProof.D B history op Δ E := by
    apply ReadyProof.useSequent [K] (wrapS (eqSuccReflect eqSymbol hEq (.var 2) k') (PRAReady.eqSuccReflect hEq (.var 2) k'))
    intro z hz; have he:=List.mem_singleton.mp hz; subst z; exact ReadyProof.hyp List.mem_cons_self
  let Jx := Formula.arith ltSymbol [.var 2,n'] true
  have hJx : ReadyProof.D B history op Δ Jx := by
    let gs:List Guard:=[⟨eqSymbol,[.var 2,k'],true⟩]
    let g:Guard:=⟨ltSymbol,[.var 2,n'],true⟩
    have hguard : ∀ env, (∀ a∈gs, runtimeTruth history op a.symbol (a.args.map (NTerm.eval env))=a.sign) →
        runtimeTruth history op g.symbol (g.args.map (NTerm.eval env))=g.sign:=by
      intro env h
      have he : env 2=k'.eval env := (hEq _ _).mp (h _ List.mem_cons_self)
      apply (hLt _ _).mpr
      change env 2<k'.succ.eval env
      rw [NTerm.succ,NTerm.eval_add]; omega
    have d:S B history op [Jx,E.neg]:=by
      -- This original two-literal arithmetic clause is verified in every PRA model.
      refine wrapS (guardedArithmetic gs g hguard) ?_
      intro A hA
      have e:A=[Jx,E.neg]:=by simpa [guardedArithmetic,StandardProof.atomicRoster,gs,g,Jx,E] using hA
      subst A
      exact eqToSuccLtPRA history op (.var 2) k'
    apply ReadyProof.useSequent [E] d
    intro z hz; have he:=List.mem_singleton.mp hz; subst z; exact hE
  let Ox := graphAtom pathLookupPR [u',.var 2] (.var 1)
  have hOx : ReadyProof.D B history op Δ Ox := by
    apply ReadyProof.useSequent [L,G,Qx,Jx] (wrapS (pathLookupStepOld parity ltSymbol hLt u' a' v' n' (.var 2) (.var 1)) (PRAReady.pathLookupStepOld parity hLt u' a' v' n' (.var 2) (.var 1)))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=Jx
    · subst z; exact hJx
    · have h : z=L ∨ z=G ∨ z=Qx := by grind
      exact ReadyProof.hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
  let OLast := graphAtom pathLookupPR [u',k'] (.var 1)
  have hOLast : ReadyProof.D B history op Δ OLast := by
    apply ReadyProof.useSequent [Ox,E] (wrapS (lookupEqIndex parity eqSymbol hEq u' (.var 2) k' (.var 1)) (PRAReady.lookupEqIndex parity hEq u' (.var 2) k' (.var 1)))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=Ox
    · subst z; exact hOx
    · have h:=hz.resolve_left he; subst z; exact hE
  let Ex := Formula.arith eqSymbol [b',.var 1] true
  have hEx : ReadyProof.D B history op Δ Ex := by
    apply ReadyProof.useSequent [Last,OLast] (wrapS (graphFunctional parity eqSymbol hEq pathLookupPR [u',k'] rfl b' (.var 1)) (PRAReady.graphFunctional parity hEq pathLookupPR [u',k'] rfl b' (.var 1)))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=Last
    · subst z; exact ReadyProof.hyp (by simp [Δ,Γ])
    · have h:=hz.resolve_left he; subst z; exact hOLast
  let Ny := graphAtom pathLookupPR [v',n'] (.var 0)
  have hNy : ReadyProof.D B history op Δ Ny := by
    apply ReadyProof.useSequent [Qy,K] (wrapS (lookupEqIndex parity eqSymbol hEq v' (.var 2 : NTerm).succ n' (.var 0)) (PRAReady.lookupEqIndex parity hEq v' (.var 2 : NTerm).succ n' (.var 0)))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    exact ReadyProof.hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
  let Ey' := Formula.arith eqSymbol [.var 0,a'] true
  have hEy' : ReadyProof.D B history op Δ Ey' := by
    apply ReadyProof.useSequent [L,G,Ny] (wrapS (pathLookupStepLast parity eqSymbol hEq u' a' v' n' (.var 0)) (PRAReady.pathLookupStepLast parity hEq u' a' v' n' (.var 0)))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=Ny
    · subst z; exact hNy
    · have h : z=L ∨ z=G := by grind
      exact ReadyProof.hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
  let Ey := Formula.arith eqSymbol [a',.var 0] true
  have hEy : ReadyProof.D B history op Δ Ey := by
    apply ReadyProof.useSequent [Ey'] (wrapS (eqSymClause eqSymbol hEq a' (.var 0)) (PRAReady.eqSymClause hEq a' (.var 0)))
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact hEy'
  let Mid := minRelBad i ltSymbol R (.var 0) b'
  have hMid : ReadyProof.D B history op Δ Mid := by
    apply ReadyProof.useSequent [New,Ey] (wrapS (minRelTransportY i ltSymbol eqSymbol R hR hEq b' a' (.var 0)) (minRelTransportY_ready history op i R hR hEq b' a' (.var 0)))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=New
    · subst z; exact ReadyProof.hyp (by simp [Δ,Γ])
    · have h:=hz.resolve_left he; subst z; exact hEy
  apply ReadyProof.useSequent [Mid,Ex] (wrapS (minRelTransportX i ltSymbol eqSymbol R hR hEq (.var 0) b' (.var 1)) (minRelTransportX_ready history op i R hR hEq (.var 0) b' (.var 1)))
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases he : z=Mid
  · subst z; exact hMid
  · have h:=hz.resolve_left he; subst z; exact hEx


#print axioms appendEdgeNewR
end ParameterFreeReaders.Buchholz.ID.ND
