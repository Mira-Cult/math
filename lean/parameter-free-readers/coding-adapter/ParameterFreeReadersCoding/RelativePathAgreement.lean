import ParameterFreeReadersCoding.RelativePathAgreementFormula
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open PRSource (graphAtom graphRename graphBody graphFunctional inductionTotal)
open Candidates (useSequent withGraph)
open Candidates.ND (Derives hyp andLeft andRight impIntro impElim allIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def eqTransClause (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (x y z : NTerm) :
    StandardProof B truth [.arith eq [x,z] true,.arith eq [x,y] false,.arith eq [y,z] false] := by
  apply guardedArithmetic [⟨eq,[x,y],true⟩,⟨eq,[y,z],true⟩] ⟨eq,[x,z],true⟩
  intro env h
  have hx : x.eval env=y.eval env := (hEq _ _).mp (h _ List.mem_cons_self)
  have hy : y.eval env=z.eval env := (hEq _ _).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact (hEq _ _).mpr (hx.trans hy)

def pathsAgreeZero (parity : PRSource.GraphParity truth) (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (n m r u v : NTerm) :
    StandardProof B truth [pathsAgree i lt eq R n m r u v (.num 0)] := by
  change Derives B truth [] (pathsAgree i lt eq R n m r u v (.num 0))
  apply impIntro
  apply impIntro
  apply allIntro
  apply allIntro
  apply impIntro
  apply impIntro
  apply impIntro
  apply impIntro
  simp only [List.map_cons,List.map_nil,pathRecordRename _ _ _ hR]
  let n' := shiftT2 n
  let m' := shiftT2 m
  let r' := shiftT2 r
  let u' := shiftT2 u
  let v' := shiftT2 v
  let L := Formula.arith lt [.num 0,n'] true
  let M := Formula.arith lt [.num 0,m'] true
  let X := graphAtom pathLookupPR [u',.num 0] (.var 1)
  let Y := graphAtom pathLookupPR [v',.num 0] (.var 0)
  let P := pathRecord i lt R n' r' u'
  let Q := pathRecord i lt R m' r' v'
  let Γ := [Y,X,M,L,Q,P]
  change Derives B truth Γ (.arith eq [.var 1,.var 0] true)
  have hp : Derives B truth Γ P := hyp (by simp [Γ])
  have hq : Derives B truth Γ Q := hyp (by simp [Γ])
  let R₁ := graphAtom pathLookupPR [u',.num 0] r'
  let R₂ := graphAtom pathLookupPR [v',.num 0] r'
  have hR₁ : Derives B truth Γ R₁ := andLeft (andRight hp)
  have hR₂ : Derives B truth Γ R₂ := andLeft (andRight hq)
  let E₁ := Formula.arith eq [.var 1,r'] true
  let E₂ := Formula.arith eq [r',.var 0] true
  have hE₁ : Derives B truth Γ E₁ := by
    apply useSequent [X,R₁] (graphFunctional parity eq hEq pathLookupPR [u',.num 0] rfl (.var 1) r')
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=X
    · subst z; exact hyp (by simp [Γ])
    · have h:=hz.resolve_left he; subst z; exact hR₁
  have hE₂ : Derives B truth Γ E₂ := by
    apply useSequent [R₂,Y] (graphFunctional parity eq hEq pathLookupPR [v',.num 0] rfl r' (.var 0))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=R₂
    · subst z; exact hR₂
    · have h:=hz.resolve_left he; subst z; exact hyp List.mem_cons_self
  apply useSequent [E₁,E₂] (eqTransClause eq hEq (.var 1) r' (.var 0))
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases he : z=E₁
  · subst z; exact hE₁
  · have h:=hz.resolve_left he; subst z; exact hE₂

/-- Actual source coherence step: two canonical finite paths agree at
the next position whenever they agree at the previous one. -/
def pathsAgreeStep (parity : PRSource.GraphParity truth) (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (n m r u v j : NTerm) :
    Derives B truth [pathsAgree i lt eq R n m r u v j] (pathsAgree i lt eq R n m r u v j.succ) := by
  apply impIntro
  apply impIntro
  apply allIntro
  apply allIntro
  apply impIntro
  apply impIntro
  apply impIntro
  apply impIntro
  simp only [List.map_cons,List.map_nil,pathRecordRename _ _ _ hR,pathsAgreeRename _ _ _ _ hR]
  let n' := shiftT2 n
  let m' := shiftT2 m
  let r' := shiftT2 r
  let u' := shiftT2 u
  let v' := shiftT2 v
  let j' := shiftT2 j
  let L := Formula.arith lt [j'.succ,n'] true
  let M := Formula.arith lt [j'.succ,m'] true
  let X := graphAtom pathLookupPR [u',j'.succ] (.var 1)
  let Y := graphAtom pathLookupPR [v',j'.succ] (.var 0)
  let P := pathRecord i lt R n' r' u'
  let Q := pathRecord i lt R m' r' v'
  let H := pathsAgree i lt eq R n' m' r' u' v' j'
  have hs (x : NTerm) : shiftT2 x.succ=(shiftT2 x).succ := by cases x <;> rfl
  rw [hs]
  let Γ := [Y,X,M,L,Q,P,H]
  change Derives B truth Γ (.arith eq [.var 1,.var 0] true)
  apply withGraph parity pathLookupPR [u',j'] rfl
  -- Keep the original record hypotheses in the context, and introduce
  -- the previous lookup of the second path with a second fresh variable.
  simp only [Γ,List.map_cons,List.map_nil,graphBody]
  change Derives B truth
    (graphAtom pathLookupPR [u'.rename Nat.succ,j'.rename Nat.succ] (.var 0)::Γ.map (Formula.rename Nat.succ))
    (.arith eq [.var 2,.var 1] true)
  apply withGraph parity pathLookupPR [v'.rename Nat.succ,j'.rename Nat.succ] rfl
  simp only [List.map_cons,graphBody,graphRename,Formula.rename]
  let n'' := shiftT2 n'
  let m'' := shiftT2 m'
  let r'' := shiftT2 r'
  let u'' := shiftT2 u'
  let v'' := shiftT2 v'
  let j'' := shiftT2 j'
  let Lu := graphAtom pathLookupPR [u'',j''] (.var 1)
  let Lv := graphAtom pathLookupPR [v'',j''] (.var 0)
  let Δ := Lv::Lu::(Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)
  change Derives B truth Δ (.arith eq [.var 3,.var 2] true)
  have hLu : Derives B truth Δ Lu := hyp (List.mem_cons_of_mem _ List.mem_cons_self)
  have hLv : Derives B truth Δ Lv := hyp List.mem_cons_self
  have lifted (z : Formula) (hz : z∈Γ) :
    Derives B truth Δ ((z.rename Nat.succ).rename Nat.succ) := by
    apply hyp
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    exact ⟨z.rename Nat.succ,List.mem_map.mpr ⟨z,hz,rfl⟩,rfl⟩
  have hp := lifted P (by simp [Γ])
  have hq := lifted Q (by simp [Γ])
  have hh := lifted H (by simp [Γ])
  have hl := lifted L (by simp [Γ])
  have hm := lifted M (by simp [Γ])
  have hx := lifted X (by simp [Γ])
  have hy := lifted Y (by simp [Γ])
  unfold P at hp
  unfold Q at hq
  unfold H at hh
  rw [pathRecordRename _ _ _ hR,pathRecordRename _ _ _ hR] at hp hq
  rw [pathsAgreeRename _ _ _ _ hR,pathsAgreeRename _ _ _ _ hR] at hh
  have hP : Derives B truth Δ (pathRecord i lt R n'' r'' u'') := hp
  have hQ : Derives B truth Δ (pathRecord i lt R m'' r'' v'') := hq
  have hH : Derives B truth Δ (pathsAgree i lt eq R n'' m'' r'' u'' v'' j'') := hh
  have hL : Derives B truth Δ (.arith lt [j''.succ,n''] true) := by
    unfold L at hl; simp only [Formula.rename,List.map_cons,List.map_nil] at hl
    rw [←hs]
    exact hl
  have hM : Derives B truth Δ (.arith lt [j''.succ,m''] true) := by
    unfold M at hm; simp only [Formula.rename,List.map_cons,List.map_nil] at hm
    rw [←hs]
    exact hm
  have hX : Derives B truth Δ (graphAtom pathLookupPR [u'',j''.succ] (.var 3)) := by
    unfold X at hx; rw [graphRename,graphRename] at hx
    rw [←hs]; exact hx
  have hY : Derives B truth Δ (graphAtom pathLookupPR [v'',j''.succ] (.var 2)) := by
    unfold Y at hy; rw [graphRename,graphRename] at hy
    rw [←hs]; exact hy
  let J₁ := Formula.arith lt [j''.succ,n''] true
  let J₂ := Formula.arith lt [j''.succ,m''] true
  have hJ₁ : Derives B truth Δ (.arith lt [j'',n''] true) := by
    apply useSequent [J₁] (ltSuccDrop lt hLt j'' n'')
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact hL
  have hJ₂ : Derives B truth Δ (.arith lt [j'',m''] true) := by
    apply useSequent [J₂] (ltSuccDrop lt hLt j'' m'')
    intro z hz; have h:=List.mem_singleton.mp hz; subst z; exact hM
  have hA : Derives B truth Δ (pathAgreement lt eq n'' m'' u'' v'' j'') := impElim (impElim hH hP) hQ
  let E := Formula.arith eq [.var 1,.var 0] true
  have hE : Derives B truth Δ E := agreementElim lt eq n'' m'' u'' v'' j'' (.var 1) (.var 0) Δ hA hJ₁ hJ₂ hLu hLv
  have hEdgeU : Derives B truth Δ (edgeChecks i lt R n'' u'') := andRight (andRight (andRight hP))
  have hEdgeV : Derives B truth Δ (edgeChecks i lt R m'' v'') := andRight (andRight (andRight hQ))
  let A := minRelBad i lt R (.var 3) (.var 1)
  let B' := minRelBad i lt R (.var 2) (.var 0)
  let A' := minRelBad i lt R (.var 3) (.var 0)
  have ha : Derives B truth Δ A := edgeCheckElim i lt R hR n'' u'' j'' (.var 1) (.var 3) Δ hEdgeU hL hLu hX
  have hb : Derives B truth Δ B' := edgeCheckElim i lt R hR m'' v'' j'' (.var 0) (.var 2) Δ hEdgeV hM hLv hY
  have ha' : Derives B truth Δ A' := by
    apply useSequent [A,E] (minRelTransportX i lt eq R hR hEq (.var 3) (.var 1) (.var 0))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=A
    · subst z; exact ha
    · have h:=hz.resolve_left he; subst z; exact hE
  apply useSequent [A',B'] (.weaken (by simp [Sequent.Sub,A',B'])
    (leastRelUnique i lt eq R hR (.var 3) (.var 2) (.var 0) hLt hEq))
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases he : z=A'
  · subst z; exact ha'
  · have h:=hz.resolve_left he; subst z; exact hb

#print axioms pathsAgreeZero
#print axioms pathsAgreeStep
end ParameterFreeReaders.Buchholz.ID.ND

namespace ParameterFreeReaders.Buchholz.ID.ND
open PRSource (inductionTotal)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Literal source proof that all finite canonical relative paths from
one root agree on their common coordinates, including nonstandard
lengths in arbitrary models of the source arithmetic. -/
def relativePathsAgree (parity : PRSource.GraphParity truth) (i lt eq : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (n m r u v j : NTerm) :
    StandardProof B truth [pathsAgree i lt eq R n m r u v j] := by
  let F := pathsAgree i lt eq R (n.rename Nat.succ) (m.rename Nat.succ) (r.rename Nat.succ)
    (u.rename Nat.succ) (v.rename Nat.succ) (.var 0)
  have he (x : NTerm) : F.at x=pathsAgree i lt eq R n m r u v x := by
    unfold F Formula.at
    rw [pathsAgreeSubst _ _ _ _ hR,shiftCancel,shiftCancel,shiftCancel,shiftCancel,shiftCancel]
    rfl
  have ht (x : NTerm) :
      ((x.rename Nat.succ).rename (renLift Nat.succ)).subst (argSub (.var 0 : NTerm).succ)=x.rename Nat.succ := by cases x <;> rfl
  have hStep : F.shiftParams.at (.var 0 : NTerm).succ=pathsAgree i lt eq R
      (n.rename Nat.succ) (m.rename Nat.succ) (r.rename Nat.succ) (u.rename Nat.succ) (v.rename Nat.succ) (.var 0 : NTerm).succ := by
    unfold F Formula.shiftParams Formula.at
    rw [pathsAgreeRename _ _ _ _ hR,pathsAgreeSubst _ _ _ _ hR,ht,ht,ht,ht,ht]
    rfl
  rw [←he]
  apply inductionTotal F j
  · rw [he]; exact pathsAgreeZero parity i lt eq R hR hEq n m r u v
  · rw [hStep]
    exact .weaken (by simp [Sequent.Sub,F])
      (pathsAgreeStep parity i lt eq R hR hLt hEq (n.rename Nat.succ) (m.rename Nat.succ) (r.rename Nat.succ)
        (u.rename Nat.succ) (v.rename Nat.succ) (.var 0))

#print axioms relativePathsAgree
end ParameterFreeReaders.Buchholz.ID.ND
