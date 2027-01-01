import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RelativeReadinessNode
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open ParameterFreeReaders.PackedWords (lengthPR)
open PRSource (graphAtom graphRename graphFunctional)
open Candidates (useSequent)
open Candidates.ND (Derives hyp orElim allIntro impIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def appendEdgeContext (i lt : Nat) (R : Formula) (u' a' b' v' k' : NTerm) : Sequent :=
  [graphAtom pathLookupPR [v',(.var 2 : NTerm).succ] (.var 0),
    graphAtom pathLookupPR [v',.var 2] (.var 1),
    .arith lt [(.var 2 : NTerm).succ,k'.succ.succ] true,
    edgeChecks i lt R k'.succ u',graphAtom lengthPR [u'] k'.succ,
    graphAtom pathExtendPR [u',a'] v',graphAtom pathLookupPR [u',k'] b',
    minRelBad i lt R a' b']

def appendEdgeOld (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (_hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (u' a' b' v' k' : NTerm) :
    Derives B truth (.arith lt [(.var 2 : NTerm).succ,k'.succ] true::appendEdgeContext i lt R u' a' b' v' k')
      (minRelBad i lt R (.var 0) (.var 1)) := by
  let n' := k'.succ
  let L := graphAtom lengthPR [u'] n'
  let G := graphAtom pathExtendPR [u',a'] v'
  let X := edgeChecks i lt R n' u'
  let Last := graphAtom pathLookupPR [u',k'] b'
  let New := minRelBad i lt R a' b'
  let J := Formula.arith lt [(.var 2 : NTerm).succ,n'.succ] true
  let Qx := graphAtom pathLookupPR [v',.var 2] (.var 1)
  let Qy := graphAtom pathLookupPR [v',(.var 2 : NTerm).succ] (.var 0)
  let Γ : Sequent := [Qy,Qx,J,X,L,G,Last,New]
  let K := Formula.arith lt [(.var 2 : NTerm).succ,n'] true
  let Δ := K::Γ
  change Derives B truth Δ (minRelBad i lt R (.var 0) (.var 1))
  have hK' : Derives B truth Δ (.arith lt [.var 2,n'] true) := by
    apply useSequent [K] (ltSuccDrop lt hLt (.var 2) n')
    intro z hz; have he:=List.mem_singleton.mp hz; subst z; exact hyp List.mem_cons_self
  have hX : Derives B truth Δ X := hyp (by simp [Δ,Γ])
  let K' := Formula.arith lt [.var 2,n'] true
  have hx : Derives B truth Δ (graphAtom pathLookupPR [u',.var 2] (.var 1)) := by
    apply useSequent [L,G,Qx,K'] (pathLookupStepOld parity lt hLt u' a' v' n' (.var 2) (.var 1))
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=K'
    · subst z; exact hK'
    · have h : z=L ∨ z=G ∨ z=Qx := by grind
      exact hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
  have hy : Derives B truth Δ (graphAtom pathLookupPR [u',(.var 2 : NTerm).succ] (.var 0)) := by
    apply useSequent [L,G,Qy,K] (pathLookupStepOld parity lt hLt u' a' v' n' (.var 2 : NTerm).succ (.var 0))
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    exact hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
  exact edgeCheckElim i lt R hR n' u' (.var 2) (.var 1) (.var 0) Δ hX (hyp List.mem_cons_self) hx hy

def appendEdgeNew (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (u' a' b' v' k' : NTerm) :
    Derives B truth (.arith eq [(.var 2 : NTerm).succ,k'.succ] true::appendEdgeContext i lt R u' a' b' v' k')
      (minRelBad i lt R (.var 0) (.var 1)) := by
  let n' := k'.succ
  let L := graphAtom lengthPR [u'] n'
  let G := graphAtom pathExtendPR [u',a'] v'
  let X := edgeChecks i lt R n' u'
  let Last := graphAtom pathLookupPR [u',k'] b'
  let New := minRelBad i lt R a' b'
  let J := Formula.arith lt [(.var 2 : NTerm).succ,n'.succ] true
  let Qx := graphAtom pathLookupPR [v',.var 2] (.var 1)
  let Qy := graphAtom pathLookupPR [v',(.var 2 : NTerm).succ] (.var 0)
  let Γ : Sequent := [Qy,Qx,J,X,L,G,Last,New]
  let K := Formula.arith eq [(.var 2 : NTerm).succ,n'] true
  let Δ := K::Γ
  change Derives B truth Δ (minRelBad i lt R (.var 0) (.var 1))
  let E := Formula.arith eq [.var 2,k'] true
  have hE : Derives B truth Δ E := by
    apply useSequent [K] (eqSuccReflect eq hEq (.var 2) k')
    intro z hz; have he:=List.mem_singleton.mp hz; subst z; exact hyp List.mem_cons_self
  let Jx := Formula.arith lt [.var 2,n'] true
  have hJx : Derives B truth Δ Jx := by
    have d : StandardProof B truth [Jx,E.neg] := by
      apply guardedArithmetic [⟨eq,[.var 2,k'],true⟩] ⟨lt,[.var 2,n'],true⟩
      intro env h
      have he : env 2=k'.eval env := (hEq _ _).mp (h _ List.mem_cons_self)
      apply (hLt _ _).mpr
      change env 2<k'.succ.eval env
      rw [NTerm.succ,NTerm.eval_add]; omega
    apply useSequent [E] d
    intro z hz; have he:=List.mem_singleton.mp hz; subst z; exact hE
  let Ox := graphAtom pathLookupPR [u',.var 2] (.var 1)
  have hOx : Derives B truth Δ Ox := by
    apply useSequent [L,G,Qx,Jx] (pathLookupStepOld parity lt hLt u' a' v' n' (.var 2) (.var 1))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=Jx
    · subst z; exact hJx
    · have h : z=L ∨ z=G ∨ z=Qx := by grind
      exact hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
  let OLast := graphAtom pathLookupPR [u',k'] (.var 1)
  have hOLast : Derives B truth Δ OLast := by
    apply useSequent [Ox,E] (lookupEqIndex parity eq hEq u' (.var 2) k' (.var 1))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=Ox
    · subst z; exact hOx
    · have h:=hz.resolve_left he; subst z; exact hE
  let Ex := Formula.arith eq [b',.var 1] true
  have hEx : Derives B truth Δ Ex := by
    apply useSequent [Last,OLast] (graphFunctional parity eq hEq pathLookupPR [u',k'] rfl b' (.var 1))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=Last
    · subst z; exact hyp (by simp [Δ,Γ])
    · have h:=hz.resolve_left he; subst z; exact hOLast
  let Ny := graphAtom pathLookupPR [v',n'] (.var 0)
  have hNy : Derives B truth Δ Ny := by
    apply useSequent [Qy,K] (lookupEqIndex parity eq hEq v' (.var 2 : NTerm).succ n' (.var 0))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    exact hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
  let Ey' := Formula.arith eq [.var 0,a'] true
  have hEy' : Derives B truth Δ Ey' := by
    apply useSequent [L,G,Ny] (pathLookupStepLast parity eq hEq u' a' v' n' (.var 0))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=Ny
    · subst z; exact hNy
    · have h : z=L ∨ z=G := by grind
      exact hyp (by simp only [Δ,Γ,List.mem_cons]; grind)
  let Ey := Formula.arith eq [a',.var 0] true
  have hEy : Derives B truth Δ Ey := by
    apply useSequent [Ey'] (eqSymClause eq hEq a' (.var 0))
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact hEy'
  let Mid := minRelBad i lt R (.var 0) b'
  have hMid : Derives B truth Δ Mid := by
    apply useSequent [New,Ey] (minRelTransportY i lt eq R hR hEq b' a' (.var 0))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=New
    · subst z; exact hyp (by simp [Δ,Γ])
    · have h:=hz.resolve_left he; subst z; exact hEy
  apply useSequent [Mid,Ex] (minRelTransportX i lt eq R hR hEq (.var 0) b' (.var 1))
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases he : z=Mid
  · subst z; exact hMid
  · have h:=hz.resolve_left he; subst z; exact hEx

def appendEdgeChecksSplit (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (u a b v k : NTerm) :
    Derives B truth [edgeChecks i lt R k.succ u,graphAtom lengthPR [u] k.succ,
      graphAtom pathExtendPR [u,a] v,graphAtom pathLookupPR [u,k] b,minRelBad i lt R a b]
      (edgeChecks i lt R k.succ.succ v) := by
  apply allIntro
  apply allIntro
  apply allIntro
  apply impIntro
  apply impIntro
  apply impIntro
  simp only [List.map_cons,List.map_nil,edgeChecksRename _ _ _ hR,graphRename,minRelBadRename _ _ _ hR]
  let u' := shiftT3 u
  let a' := shiftT3 a
  let b' := shiftT3 b
  let v' := shiftT3 v
  let k' := shiftT3 k
  let n' := k'.succ
  let L := graphAtom lengthPR [u'] n'
  let G := graphAtom pathExtendPR [u',a'] v'
  let X := edgeChecks i lt R n' u'
  let Last := graphAtom pathLookupPR [u',k'] b'
  let New := minRelBad i lt R a' b'
  let J := Formula.arith lt [(.var 2 : NTerm).succ,n'.succ] true
  let Qx := graphAtom pathLookupPR [v',.var 2] (.var 1)
  let Qy := graphAtom pathLookupPR [v',(.var 2 : NTerm).succ] (.var 0)
  let Γ : Sequent := [Qy,Qx,J,X,L,G,Last,New]
  have hs (x : NTerm) : shiftT3 x.succ=(shiftT3 x).succ := by cases x <;> rfl
  rw [hs,hs]
  change Derives B truth [Qy,Qx,J,edgeChecks i lt R (shiftT3 k.succ) u',graphAtom lengthPR [u'] (shiftT3 k.succ),G,Last,New] _
  rw [hs]
  change Derives B truth Γ (minRelBad i lt R (.var 0) (.var 1))
  have hSplit : Derives B truth Γ (.disj (.arith lt [(.var 2 : NTerm).succ,n'] true)
      (.arith eq [(.var 2 : NTerm).succ,n'] true)) := by
    apply useSequent [J] (ltStepSplit lt eq hLt hEq (.var 2 : NTerm).succ n')
    intro z hz; have he:=List.mem_singleton.mp hz; subst z; exact hyp (by simp [Γ])
  apply orElim hSplit
  · exact appendEdgeOld parity i lt eq R hR hLt hEq u' a' b' v' k'
  · exact appendEdgeNew parity i lt eq R hR hLt hEq u' a' b' v' k'

theorem appendEdgeChecksSplitExact (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (u a b v k : NTerm) :
    appendEdgeChecksSplit (B:=B) parity i lt eq R hR hLt hEq u a b v k =
      appendEdgeChecks parity i lt eq R hR hLt hEq u a b v k := by rfl
end ParameterFreeReaders.Buchholz.ID.ND
