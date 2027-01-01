import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyRelativeTableHelpersR
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B:Bank}
def tableAgreeIntroR (history:PR 2)(op:PR 3)(i:Nat)(R:Formula)(hR:∀ n∈R.free,n<2)
    (r k x:NTerm)(Γ:Sequent)
    (d:ReadyProof.D B history op (tableAgreeContext i ltSymbol R r k x Γ) (graphAtom pathLookupPR [shiftT3 x,.var 2] (.var 0))):
    ReadyProof.D B history op Γ (tableAgreement i ltSymbol R r k x):=
  wrap (tableAgreeIntro i ltSymbol R hR r k x Γ d.val)
    (tableAgreeIntro_ready history op i R hR r k x Γ d.val d.property)

def tableInvariantInitialR (history:PR 2)(op:PR 3)(parity:PRSource.GraphParity (runtimeTruth history op)) (i : Nat)
    (R : Formula) (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y) (r : NTerm) :
    ReadyProof.S B history op [tableInvariant i ltSymbol R r (.num 0) r] := by
  change ReadyProof.D B history op [] (tableInvariant i ltSymbol R r (.num 0) r)
  unfold tableInvariant
  apply ReadyProof.impIntro
  refine ReadyProof.andIntro (ReadyProof.hyp List.mem_cons_self) ?_
  apply tableAgreeIntroR history op i R hR
  let r':=shiftT3 r
  let j : NTerm := .var 2
  let y : NTerm := .var 1
  let z : NTerm := .var 0
  let L:=graphAtom pathLookupPR [y,j] z
  let V:=branchValue i ltSymbol R r' j y
  let H:=Formula.arith ltSymbol [j,.num 1] true
  let Γ:=[L,V,H,graphAtom lengthPR [r'] (.num 1)]
  change ReadyProof.D B history op Γ (graphAtom pathLookupPR [r',j] z)
  have hj : ReadyProof.D B history op Γ (.arith eqSymbol [j,.num 0] true) := by
    apply ReadyProof.useSequent [H] (wrapS (ltOneZero ltSymbol eqSymbol hLt hEq j) (PRAReady.ltOneZero hLt hEq j))
    intro a ha; have e:=List.mem_singleton.mp ha; subst a; exact ReadyProof.hyp (by simp [Γ])
  let E:=Formula.arith eqSymbol [j,.num 0] true
  have hV : ReadyProof.D B history op Γ (branchValue i ltSymbol R r' (.num 0) y) := by
    apply ReadyProof.useSequent [V,E] (branchIndexTransportR history op i R hR hEq r' j (.num 0) y)
    intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    by_cases he : a=V
    · subst a; exact ReadyProof.hyp (by simp [Γ])
    · have e:=ha.resolve_left he; subst a; exact hj
  have hy : ReadyProof.D B history op Γ (.arith eqSymbol [y,r'] true) := by
    apply ReadyProof.useSequent [branchValue i ltSymbol R r' (.num 0) y] (wrapS (relativeBranchRoot parity i ltSymbol eqSymbol R hR hEq r' y) (relativeBranchRoot_ready history op parity i R hR hEq r' y))
    intro a ha; have e:=List.mem_singleton.mp ha; subst a; exact hV
  apply ReadyProof.useSequent [L,.arith eqSymbol [y,r'] true] (wrapS (lookupTransportTable parity eqSymbol hEq y r' j z) (PRAReady.lookupTransportTable parity hEq y r' j z))
  intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he : a=L
  · subst a; exact ReadyProof.hyp List.mem_cons_self
  · have e:=ha.resolve_left he; subst a; exact hy

/-- Given two adjacent canonical branch nodes joined by one appended
cell, agreement of all old cells is inherited at the successor.
The new last cell is matched by uniqueness of the canonical branch
value. This proof takes place inside the actual finite ID theory. -/
def tableAgreementStepBodyR (history:PR 2)(op:PR 3)(parity:PRSource.GraphParity (runtimeTruth history op)) (i : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (r k u v a j y z : NTerm) (Γ : Sequent)
    (oldAgree : ReadyProof.D B history op Γ (tableAgreement i ltSymbol R r k u))
    (oldLen : ReadyProof.D B history op Γ (graphAtom lengthPR [u] k.succ))
    (append : ReadyProof.D B history op Γ (graphAtom pathExtendPR [u,a] v))
    (newBranch : ReadyProof.D B history op Γ (branchValue i ltSymbol R r k.succ v))
    (within : ReadyProof.D B history op Γ (.arith ltSymbol [j,k.succ.succ] true))
    (branchJ : ReadyProof.D B history op Γ (branchValue i ltSymbol R r j y))
    (lookupJ : ReadyProof.D B history op Γ (graphAtom pathLookupPR [y,j] z)) :
    ReadyProof.D B history op Γ (graphAtom pathLookupPR [v,j] z) := by
  let C:=Formula.arith ltSymbol [j,k.succ] true
  let L:=graphAtom pathLookupPR [u,j] z
  let G:=graphAtom lengthPR [u] k.succ
  let A:=graphAtom pathExtendPR [u,a] v
  let P:=Formula.arith ltSymbol [j,k.succ.succ] true
  let V:=branchValue i ltSymbol R r j y
  let L' := graphAtom pathLookupPR [y,j] z
  have inc (q : Formula) (D : Formula) (d : ReadyProof.D B history op Γ q) :
      ReadyProof.D B history op (D::Γ) q := ReadyProof.weaken (by intro b hb; exact List.mem_cons_of_mem _ hb) d
  apply ReadyProof.orElim (ReadyProof.em Γ C)
  · let Δ:=C::Γ
    have hC : ReadyProof.D B history op Δ C := ReadyProof.hyp List.mem_cons_self
    have hL : ReadyProof.D B history op Δ L := tableAgreeElimR history op i R hR r k u j y z Δ
      (inc _ _ oldAgree) hC (inc _ _ branchJ) (inc _ _ lookupJ)
    apply ReadyProof.useSequent [G,A,L,C] (wrapS (lookupExtendForward parity ltSymbol hLt u a v k.succ j z) (PRAReady.lookupExtendForward parity hLt u a v k.succ j z))
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases he : q=G
    · subst q; exact inc _ _ oldLen
    · have he':=hq.resolve_left he
      by_cases hA : q=A
      · subst q; exact inc _ _ append
      · have he'':=he'.resolve_left hA
        by_cases hL' : q=L
        · subst q; exact hL
        · have e:=he''.resolve_left hL'; subst q; exact hC
  · let Δ:=C.neg::Γ
    let E:=Formula.arith eqSymbol [j,k.succ] true
    have he : ReadyProof.D B history op Δ E := by
      apply ReadyProof.useSequent [P,C.neg] (wrapS (ltNextEqual ltSymbol eqSymbol hLt hEq j k.succ) (PRAReady.ltNextEqual hLt hEq j k.succ))
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e : q=P
      · subst q; exact inc _ _ within
      · have e':=hq.resolve_left e; subst q; exact ReadyProof.hyp List.mem_cons_self
    let V' := branchValue i ltSymbol R r k.succ y
    let N := branchValue i ltSymbol R r k.succ v
    have hy : ReadyProof.D B history op Δ V' := by
      apply ReadyProof.useSequent [V,E] (branchIndexTransportR history op i R hR hEq r j k.succ y)
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e : q=V
      · subst q; exact inc _ _ branchJ
      · have e':=hq.resolve_left e; subst q; exact he
    let F:=Formula.arith eqSymbol [y,v] true
    have hf : ReadyProof.D B history op Δ F := by
      apply ReadyProof.useSequent [V',N] (relativeBranchUniqueR history op parity i R hR hLt hEq r k.succ y v)
      intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      by_cases e : q=V'
      · subst q; exact hy
      · have e':=hq.resolve_left e; subst q; exact inc _ _ newBranch
    apply ReadyProof.useSequent [L',F] (wrapS (lookupTransportTable parity eqSymbol hEq y v j z) (PRAReady.lookupTransportTable parity hEq y v j z))
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases e : q=L'
    · subst q; exact inc _ _ lookupJ
    · have e':=hq.resolve_left e; subst q; exact hf

def tableStepCoreR (history:PR 2)(op:PR 3)(parity:PRSource.GraphParity (runtimeTruth history op)) (i : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2) (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (r k u v a : NTerm) :
    ReadyProof.D B history op [graphAtom pathExtendPR [u,a] v,tableInvariant i ltSymbol R r k u,
      branchValue i ltSymbol R r k.succ v,graphAtom lengthPR [r] (.num 1)]
      (.conj (graphAtom lengthPR [v] k.succ.succ) (tableAgreement i ltSymbol R r k.succ v)) := by
  let E:=graphAtom pathExtendPR [u,a] v
  let I:=tableInvariant i ltSymbol R r k u
  let N:=branchValue i ltSymbol R r k.succ v
  let Root:=graphAtom lengthPR [r] (.num 1)
  let Γ:=[E,I,N,Root]
  change ReadyProof.D B history op Γ _
  have hI : ReadyProof.D B history op Γ I := ReadyProof.hyp (by simp [Γ])
  have hR' : ReadyProof.D B history op Γ Root := ReadyProof.hyp (by simp [Γ])
  have hInv:=ReadyProof.impElim hI hR'
  have hLen : ReadyProof.D B history op Γ (graphAtom lengthPR [u] k.succ) := ReadyProof.andLeft hInv
  apply ReadyProof.andIntro
  · apply ReadyProof.useSequent [graphAtom lengthPR [u] k.succ,E] (wrapS (pathLengthStep parity u a v k.succ) (PRAReady.pathLengthStep parity u a v k.succ))
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases he : z=E
    · subst z; exact ReadyProof.hyp List.mem_cons_self
    · have e:=hz.resolve_right he; subst z; exact hLen
  · apply tableAgreeIntroR history op i R hR
    let r':=shiftT3 r
    let k':=shiftT3 k
    let u':=shiftT3 u
    let v':=shiftT3 v
    let a':=shiftT3 a
    let j : NTerm:=.var 2
    let y : NTerm:=.var 1
    let z : NTerm:=.var 0
    let L:=graphAtom pathLookupPR [y,j] z
    let P:=branchValue i ltSymbol R r' j y
    let H:=Formula.arith ltSymbol [j,k'.succ.succ] true
    let E':=graphAtom pathExtendPR [u',a'] v'
    let I':=tableInvariant i ltSymbol R r' k' u'
    let N':=branchValue i ltSymbol R r' k'.succ v'
    let Root':=graphAtom lengthPR [r'] (.num 1)
    let Δ:=[L,P,H,E',I',N',Root']
    unfold tableAgreeContext Γ E I N Root
    simp only [List.map_cons,List.map_nil,graphRename,tableInvariantRename _ _ _ hR,branchValueRename _ _ _ hR]
    have hsucc (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
    simp only [shiftT3,shiftT2,hsucc]
    change ReadyProof.D B history op Δ (graphAtom pathLookupPR [v',j] z)
    have hI' : ReadyProof.D B history op Δ I' := ReadyProof.hyp (by simp [Δ])
    have hRoot' : ReadyProof.D B history op Δ Root' := ReadyProof.hyp (by simp [Δ])
    have hT:=ReadyProof.impElim hI' hRoot'
    have hE : ReadyProof.D B history op Δ E' := ReadyProof.hyp (by simp [Δ])
    have hN : ReadyProof.D B history op Δ N' := ReadyProof.hyp (by simp [Δ])
    have hH : ReadyProof.D B history op Δ H := ReadyProof.hyp (by simp [Δ])
    have hP : ReadyProof.D B history op Δ P := ReadyProof.hyp (by simp [Δ])
    exact tableAgreementStepBodyR history op parity i R hR hLt hEq r' k' u' v' a' j y z Δ
      (ReadyProof.andRight hT) (ReadyProof.andLeft hT) hE hN hH hP (ReadyProof.hyp List.mem_cons_self)

def tableInvariantStepR (history:PR 2)(op:PR 3)(parity:PRSource.GraphParity (runtimeTruth history op)) (i : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2) (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (edgeAppend : ∀ u v, ReadyProof.D B history op [relAt R v u] (appendRel u v))
    (r k u v : NTerm) :
    ReadyProof.D B history op [tableInvariant i ltSymbol R r k u,relAt R v u,
      branchValue i ltSymbol R r k u,branchValue i ltSymbol R r k.succ v]
      (tableInvariant i ltSymbol R r k.succ v) := by
  unfold tableInvariant at ⊢
  -- Keep the old invariant as a named formula rather than unfolding it.
  change ReadyProof.D B history op [tableInvariant i ltSymbol R r k u,relAt R v u,
      branchValue i ltSymbol R r k u,branchValue i ltSymbol R r k.succ v]
      (Candidates.ND.imp (graphAtom lengthPR [r] (.num 1))
        (.conj (graphAtom lengthPR [v] k.succ.succ) (tableAgreement i ltSymbol R r k.succ v)))
  apply ReadyProof.impIntro
  let Root:=graphAtom lengthPR [r] (.num 1)
  let I:=tableInvariant i ltSymbol R r k u
  let E:=relAt R v u
  let Old:=branchValue i ltSymbol R r k u
  let New:=branchValue i ltSymbol R r k.succ v
  let Γ:=[Root,I,E,Old,New]
  have hA : ReadyProof.D B history op Γ (appendRel u v) := by
    apply ReadyProof.useSequent [E] (edgeAppend u v)
    intro z hz; have e:=List.mem_singleton.mp hz; subst z; exact ReadyProof.hyp (by simp [Γ])
  apply ReadyProof.existsElim hA
  let r':=r.rename Nat.succ
  let k':=k.rename Nat.succ
  let u':=u.rename Nat.succ
  let v':=v.rename Nat.succ
  let a : NTerm:=.var 0
  let A':=graphAtom pathExtendPR [u',a] v'
  let I':=tableInvariant i ltSymbol R r' k' u'
  let N':=branchValue i ltSymbol R r' k'.succ v'
  let Root':=graphAtom lengthPR [r'] (.num 1)
  have hsucc (x : NTerm) : x.succ.rename Nat.succ=(x.rename Nat.succ).succ := by cases x <;> rfl
  have relAtRename (R : Formula) (hR : ∀ n∈R.free,n<2) (v u : NTerm) : (relAt R v u).rename Nat.succ=relAt R (v.rename Nat.succ) (u.rename Nat.succ) := by
    rw [Formula.rename_as_subst,relAtSubst _ hR]
    rfl
  unfold Γ Root I E Old New
  simp only [List.map_cons,List.map_nil,graphRename,tableInvariantRename _ _ _ hR,
    relAtRename _ hR,branchValueRename _ _ _ hR,Formula.rename,hsucc]
  -- Explicit transport of the remaining agreement consequent.
  have hAgree : (tableAgreement i ltSymbol R r k.succ v).rename Nat.succ=
      tableAgreement i ltSymbol R r' k'.succ v' := by
    rw [Formula.rename_as_subst,tableAgreementSubst _ _ _ hR,←NTerm.rename_as_subst,←NTerm.rename_as_subst,←NTerm.rename_as_subst,hsucc]
  rw [hAgree]
  let Δ:=[A',Root',I',relAt R v' u',branchValue i ltSymbol R r' k' u',N']
  change ReadyProof.D B history op Δ (.conj (graphAtom lengthPR [v'] k'.succ.succ) (tableAgreement i ltSymbol R r' k'.succ v'))
  apply ReadyProof.useSequent [A',I',N',Root'] (tableStepCoreR history op parity i R hR hLt hEq r' k' u' v' a)
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  exact ReadyProof.hyp (by rcases hz with rfl|rfl|rfl|rfl <;> simp [Δ])

/-- Actual internal prefix agreement along the canonical missing-node
branch of every relative tree whose edges append exactly one cell.
No analytic set existence axiom is used: this is finite ID proof data. -/
def relativeTableInvariantR (history:PR 2)(op:PR 3)(parity:PRSource.GraphParity (runtimeTruth history op)) (i : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2)
    (total:∀ r k:NTerm, ReadyProof.D B history op [.row i r false] (branchTotal i ltSymbol R r k))
    (adjacent:∀ r j x y:NTerm, ReadyProof.D B history op [branchValue i ltSymbol R r j x,branchValue i ltSymbol R r j.succ y] (minRelBad i ltSymbol R y x))
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (edgeAppend : ∀ u v, ReadyProof.D B history op [relAt R v u] (appendRel u v))
    (r k : NTerm) : ReadyProof.S B history op [branchInv i ltSymbol R (tableInvFormula i ltSymbol R) r k] := by
  apply relativeBranchInvariantWithR history op parity i R _ hR (tableInvScope _ _ _ hR) total adjacent hEq
  · intro r
    rw [tableInvAt _ _ _ hR]
    exact tableInvariantInitialR history op parity i R hR hLt hEq r
  · intro r k u v
    rw [tableInvAt _ _ _ hR,tableInvAt _ _ _ hR]
    exact tableInvariantStepR history op parity i R hR hLt hEq edgeAppend r k u v


#print axioms relativeTableInvariantR
end ParameterFreeReaders.Buchholz.ID.ND
