import ParameterFreeReadersCoding.RelativePathEdges
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open ParameterFreeReaders.PackedWords (lengthPR)
open PRSource (graphAtom graphRename graphFunctional)
open Candidates (useSequent)
open Candidates.ND (Derives hyp andIntro andLeft andRight allIntro impIntro contradiction theoremIn)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def pathLengthPos (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (k : NTerm) :
    StandardProof B truth [.arith lt [.num 0,k.succ] true] :=
  .arithmetic lt [.num 0,k.succ] true (fun env=>(hLt _ _).mpr (by change 0<k.succ.eval env; rw [NTerm.succ,NTerm.eval_add]; omega))

def pathLastLt (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (k : NTerm) :
    StandardProof B truth [.arith lt [k,k.succ] true] :=
  .arithmetic lt [k,k.succ] true (fun env=>(hLt _ _).mpr (by change k.eval env<k.succ.eval env; rw [NTerm.succ,NTerm.eval_add]; omega))

def lessOneEqZero (lt eq : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (j : NTerm) :
    StandardProof B truth [.arith eq [j,.num 0] true,.arith lt [j,.num 1] false] := by
  apply guardedArithmetic [⟨lt,[j,.num 1],true⟩] ⟨eq,[j,.num 0],true⟩
  intro env h
  have hj : j.eval env<1 := (hLt _ _).mp (h _ List.mem_cons_self)
  exact (hEq _ _).mpr (by change j.eval env=0; omega)

def succNotLessOne (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (j : NTerm) :
    StandardProof B truth [.arith lt [j.succ,.num 1] false] := by
  apply StandardProof.arithmetic
  intro env
  change truth lt [j.succ.eval env,1]=false
  cases h : truth lt [j.succ.eval env,1]
  · rfl
  · have he: j.succ.eval env<1 := (hLt _ _).mp h
    rw [NTerm.succ,NTerm.eval_add] at he; omega

def pathSingletonRecord (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (R : Formula) (_hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r u : NTerm) :
    Derives B truth [.row i r false,graphAtom pathSingletonPR [r] u]
      (pathRecord i lt R (.num 1) r u) := by
  let G := graphAtom pathSingletonPR [r] u
  let Bad := Formula.row i r false
  let Γ := [Bad,G]
  have hL : Derives B truth Γ (graphAtom lengthPR [u] (.num 1)) := by
    apply useSequent [G] (pathSingletonLength parity r u)
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact hyp (by simp [Γ])
  have hR : Derives B truth Γ (graphAtom pathLookupPR [u,.num 0] r) := by
    apply useSequent [G] (pathSingletonLookup parity r u)
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact hyp (by simp [Γ])
  have hNodes : Derives B truth Γ (nodeChecks i lt (.num 1) u) := by
    apply allIntro
    apply allIntro
    apply impIntro
    apply impIntro
    simp only [Γ,Bad,G,List.map_cons,List.map_nil,Formula.rename,graphRename]
    let r' := shiftT2 r
    let u' := shiftT2 u
    let G' := graphAtom pathSingletonPR [r'] u'
    let Bad' := Formula.row i r' false
    let L := Formula.arith lt [.var 1,.num 1] true
    let Q := graphAtom pathLookupPR [u',.var 1] (.var 0)
    let Δ := [Q,L,Bad',G']
    change Derives B truth Δ (.row i (.var 0) false)
    have he : Derives B truth Δ (.arith eq [.var 1,.num 0] true) := by
      apply useSequent [L] (lessOneEqZero lt eq hLt hEq (.var 1))
      intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact hyp (by simp [Δ])
    let E := Formula.arith eq [.var 1,.num 0] true
    let Q' := graphAtom pathLookupPR [u',.num 0] (.var 0)
    have hQ : Derives B truth Δ Q' := by
      apply useSequent [Q,E] (lookupEqIndex parity eq hEq u' (.var 1) (.num 0) (.var 0))
      intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      by_cases h : z=Q
      · subst z; exact hyp List.mem_cons_self
      · have e:=hz.resolve_left h; subst z; exact he
    let Root := graphAtom pathLookupPR [u',.num 0] r'
    have hr : Derives B truth Δ Root := by
      apply useSequent [G'] (pathSingletonLookup parity r' u')
      intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact hyp (by simp [Δ])
    let E' := Formula.arith eq [.var 0,r'] true
    have hEqR : Derives B truth Δ E' := by
      apply useSequent [Q',Root] (graphFunctional parity eq hEq pathLookupPR [u',.num 0] rfl (.var 0) r')
      intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      by_cases h : z=Q'
      · subst z; exact hQ
      · have e:=hz.resolve_left h; subst z; exact hr
    apply useSequent [Bad',E'] (rowNegEqRev i eq hEq r' (.var 0))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases h : z=Bad'
    · subst z; exact hyp (by simp [Δ])
    · have e:=hz.resolve_left h; subst z; exact hEqR
  have hEdges : Derives B truth Γ (edgeChecks i lt R (.num 1) u) := by
    apply allIntro
    apply allIntro
    apply allIntro
    apply impIntro
    apply impIntro
    apply impIntro
    apply contradiction (p:=.arith lt [(.var 2 : NTerm).succ,.num 1] true)
    · exact hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact theoremIn (succNotLessOne lt hLt (.var 2))
  exact andIntro hL (andIntro hR (andIntro hNodes hEdges))

def pathAppendRecord (parity : PRSource.GraphParity truth) (i lt eq : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r u a b v k : NTerm) :
    Derives B truth [pathRecord i lt R k.succ r u,graphAtom pathExtendPR [u,a] v,
      graphAtom pathLookupPR [u,k] b,minRelBad i lt R a b]
      (pathRecord i lt R k.succ.succ r v) := by
  let P := pathRecord i lt R k.succ r u
  let G := graphAtom pathExtendPR [u,a] v
  let Last := graphAtom pathLookupPR [u,k] b
  let M := minRelBad i lt R a b
  let Γ := [P,G,Last,M]
  let L := graphAtom lengthPR [u] k.succ
  let Root := graphAtom pathLookupPR [u,.num 0] r
  let Nodes := nodeChecks i lt k.succ u
  let Edges := edgeChecks i lt R k.succ u
  have hP : Derives B truth Γ (Formula.conj L (.conj Root (.conj Nodes Edges))) := hyp List.mem_cons_self
  have hL : Derives B truth Γ L := andLeft hP
  have hRoot : Derives B truth Γ Root := andLeft (andRight hP)
  have hNodes : Derives B truth Γ Nodes := andLeft (andRight (andRight hP))
  have hEdges : Derives B truth Γ Edges := andRight (andRight (andRight hP))
  have hG : Derives B truth Γ G := hyp (by simp [Γ])
  have hM : Derives B truth Γ M := hyp (by simp [Γ])
  let Bad := Formula.row i a false
  have hBad : Derives B truth Γ Bad := by
    have d := andRight hM
    unfold badRelAt at d
    exact andRight d
  have hL' : Derives B truth Γ (graphAtom lengthPR [v] k.succ.succ) := by
    apply useSequent [L,G] (pathLengthStep parity u a v k.succ)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=L
    · subst z; exact hL
    · have e:=hz.resolve_left he; subst z; exact hG
  let E := Formula.arith lt [.num 0,k.succ] true
  have hRoot' : Derives B truth Γ (graphAtom pathLookupPR [v,.num 0] r) := by
    apply useSequent [L,G,Root,E] (pathLookupStepForward parity lt hLt u a v k.succ (.num 0) r)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=L
    · subst z; exact hL
    · have h:=hz.resolve_left he
      by_cases he' : z=G
      · subst z; exact hG
      · have h':=h.resolve_left he'
        by_cases he'' : z=Root
        · subst z; exact hRoot
        · have e:=h'.resolve_left he''; subst z; exact theoremIn (pathLengthPos lt hLt k)
  have hNodes' : Derives B truth Γ (nodeChecks i lt k.succ.succ v) := by
    apply useSequent [Nodes,L,G,Bad] (appendNodeChecks parity i lt eq hLt hEq u a v k.succ)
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
  have hEdges' : Derives B truth Γ (edgeChecks i lt R k.succ.succ v) := by
    apply useSequent [Edges,L,G,Last,M] (appendEdgeChecks parity i lt eq R hR hLt hEq u a b v k)
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=Edges
    · subst z; exact hEdges
    · have h:=hz.resolve_left he
      by_cases he' : z=L
      · subst z; exact hL
      · have h':=h.resolve_left he'
        exact hyp (by simp only [Γ,List.mem_cons]; grind)
  exact andIntro hL' (andIntro hRoot' (andIntro hNodes' hEdges'))

#print axioms pathSingletonRecord
#print axioms pathAppendRecord
end ParameterFreeReaders.Buchholz.ID.ND
