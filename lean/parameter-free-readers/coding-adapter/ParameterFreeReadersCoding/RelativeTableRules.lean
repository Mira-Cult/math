import ParameterFreeReadersCoding.RelativeTableFormula
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (useSequent Guard graphGuard)
open Candidates.ND (Derives hyp theoremIn allIntro impIntro impElim andIntro andLeft andRight imp)
variable {B : Bank} {truth : Nat→List Nat→Bool}


def tableAgreeContext (i lt : Nat) (R : Formula) (r k _x : NTerm) (Γ : Sequent) : Sequent :=
  graphAtom pathLookupPR [.var 1,.var 2] (.var 0)::
  branchValue i lt R (shiftT3 r) (.var 2) (.var 1)::
  .arith lt [.var 2,shiftT3 k.succ] true::
  ((Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)

def tableAgreeIntro (i lt : Nat) (R : Formula) (_hR : ∀ n∈R.free,n<2)
    (r k x : NTerm) (Γ : Sequent)
    (d : Derives B truth (tableAgreeContext i lt R r k x Γ) (graphAtom pathLookupPR [shiftT3 x,.var 2] (.var 0))) :
    Derives B truth Γ (tableAgreement i lt R r k x) := by
  unfold tableAgreement tableValueAgreement
  apply allIntro
  apply impIntro
  apply allIntro
  apply allIntro
  apply impIntro
  apply impIntro
  simp only [List.map_cons,Formula.rename,shiftT2]
  exact d

def ltOneZero (lt eq : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (j : NTerm) :
    StandardProof B truth [.arith eq [j,.num 0] true,.arith lt [j,.num 1] false] := by
  apply guardedArithmetic [⟨lt,[j,.num 1],true⟩] ⟨eq,[j,.num 0],true⟩
  intro env h
  have hj := (hLt _ _).mp (h _ List.mem_cons_self)
  apply (hEq _ _).mpr
  change j.eval env<1 at hj
  change j.eval env=0
  omega

def branchIndexTransport (i lt eq : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (r j k x : NTerm) :
    StandardProof B truth [branchValue i lt R r k x,(branchValue i lt R r j x).neg,.arith eq [j,k] false] := by
  let F:=branchValue i lt R (r.rename Nat.succ) (.var 0) (x.rename Nat.succ)
  have d:=StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq F j k
  have e (t : NTerm) : F.at t=branchValue i lt R r t x := by
    unfold F Formula.at
    rw [branchValueSubst _ _ _ hR,shiftCancel,shiftCancel]; rfl
  rw [e,e] at d
  exact .weaken (by simp [Sequent.Sub]) d

def lookupTransportTable (parity : PRSource.GraphParity truth) (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (x y j z : NTerm) :
    StandardProof B truth [graphAtom pathLookupPR [y,j] z,(graphAtom pathLookupPR [x,j] z).neg,.arith eq [x,y] false] := by
  apply guardedArithmetic [graphGuard pathLookupPR [x,j] z,⟨eq,[x,y],true⟩] (graphGuard pathLookupPR [y,j] z)
  intro env h
  have hx:=(pathLookupGuard parity _ _ _ _).mp (h _ List.mem_cons_self)
  have he:=(hEq _ _).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  apply (pathLookupGuard parity _ _ _ _).mpr
  rw [←he]
  exact hx

def lookupExtendForward (parity : PRSource.GraphParity truth) (lt : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (u a v n j z : NTerm) :
    StandardProof B truth [graphAtom pathLookupPR [v,j] z,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,a] v).neg,(graphAtom pathLookupPR [u,j] z).neg,.arith lt [j,n] false] := by
  apply guardedArithmetic [graphGuard lengthPR [u] n,graphGuard pathExtendPR [u,a] v,graphGuard pathLookupPR [u,j] z,⟨lt,[j,n],true⟩]
    (graphGuard pathLookupPR [v,j] z)
  intro env h
  have hn:=(pathLengthGuard parity _ _ _).mp (h _ List.mem_cons_self)
  have hv:=(pathExtendGuard parity _ _ _ _).mp (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hz:=(pathLookupGuard parity _ _ _ _).mp (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hj:=(hLt _ _).mp (h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  apply (pathLookupGuard parity _ _ _ _).mpr
  rw [hv,pathExtendOldLookup _ _ _ (by rwa [←hn])]
  exact hz

def ltNextEqual (lt eq : Nat) (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (j k : NTerm) :
    StandardProof B truth [.arith eq [j,k] true,.arith lt [j,k.succ] false,.arith lt [j,k] true] := by
  apply guardedArithmetic [⟨lt,[j,k.succ],true⟩,⟨lt,[j,k],false⟩] ⟨eq,[j,k],true⟩
  intro env h
  have hj:=(hLt _ _).mp (h _ List.mem_cons_self)
  have hn : ¬j.eval env<k.eval env := fun hn=>by
    have hh:=h ⟨lt,[j,k],false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
    change truth lt [j.eval env,k.eval env]=false at hh
    rw [(hLt _ _).mpr hn] at hh
    contradiction
  apply (hEq _ _).mpr
  change j.eval env < k.succ.eval env at hj
  rw [NTerm.succ,NTerm.eval_add] at hj
  omega

#print axioms tableAgreeIntro
#print axioms lookupExtendForward
end ParameterFreeReaders.Buchholz.ID.ND
