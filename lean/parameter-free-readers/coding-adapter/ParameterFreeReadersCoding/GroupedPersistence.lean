import ParameterFreeReadersCoding.GroupedBadChild
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open PRSource (GraphParity)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relAt relationPersistent mergeDisj)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND
  (Derives hyp andLeft andRight existsElim allIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem relationPersistentRename (R F : Formula) (hR : ∀ n∈R.free,n<2) (r : Nat→Nat) :
    (relationPersistent R F).rename r=relationPersistent R (F.rename (renLift r)) := by
  have h1 : R.rename (renLift (renLift r))=R := by
    calc
      _=R.rename id:=by
        rw [Formula.rename_as_subst,Formula.rename_as_subst]
        apply Formula.subst_congr
        intro n hn
        have hh:=hR n hn
        have he:n=0 ∨ n=1:=by omega
        rcases he with rfl|rfl <;> rfl
      _=R:=Formula.rename_id _
  have h2 : F.shiftParams.rename (renLift (renLift r))=(F.rename (renLift r)).shiftParams := by
    unfold Formula.shiftParams
    rw [Formula.rename_comp,Formula.rename_comp]
    congr 1
    funext n
    cases n <;> rfl
  simp only [relationPersistent,Formula.rename,Formula.neg_rename,h1,h2]

/-- A bad tagged parent inherits an actual grouped bad child from
the old component's persistence proof. -/
noncomputable def groupedBadSuccessor (parity : GraphParity truth) (eq : Nat)
    (cs : List (Nat×Formula)) (hS : EdgeScope cs) (i : Nat) (R F : Formula)
    (hR : ∀ n∈R.free,n<2) (hm : (i,R)∈cs) (z : NTerm) :
    Derives B truth [taggedBad i F z,relationPersistent R F]
      (persistentChild (groupEdge eq cs (.var 0) (.var 1)) (taggedBadTemplate i F) z) := by
  let Γ:=[taggedBad i F z,relationPersistent R F]
  let G:=groupEdge eq cs (.var 0) (.var 1)
  have hb : Derives B truth Γ (taggedBad i F z):=hyp List.mem_cons_self
  apply existsElim hb
  rw [persistentChildRename _ _ (groupEdgeScope eq cs hS),←Formula.shiftParams,taggedBadShift]
  let Z:=z.rename Nat.succ
  let A:=Formula.conj (tagGraph i (.var 0) Z) F
  let Δ:=A::Γ.map (Formula.rename Nat.succ)
  change Derives B truth Δ (persistentChild G (taggedBadTemplate i F.shiftParams) Z)
  have dA : Derives B truth Δ A:=hyp List.mem_cons_self
  have hbF : Derives B truth Δ (F.shiftParams.at (.var 0)):=by rw [Formula.shiftParams_at_var];exact andRight dA
  have hp : Derives B truth Δ (relationPersistent R F.shiftParams) := by
    rw [Formula.shiftParams,←relationPersistentRename _ _ hR]
    exact hyp (by simp [Δ,Γ])
  have child:=persistentRead R F.shiftParams hR (.var 0) hp hbF
  apply existsElim child
  rw [persistentChildRename _ _ (groupEdgeScope eq cs hS),←Formula.shiftParams,taggedBadShift]
  let Z':=Z.rename Nat.succ
  let K:=Formula.conj (relAt R (.var 0) (.var 1)) F.shiftParams
  let Λ:=K::Δ.map (Formula.rename Nat.succ)
  change Derives B truth Λ (persistentChild G (taggedBadTemplate i F.shiftParams.shiftParams) Z')
  have dK : Derives B truth Λ K:=hyp List.mem_cons_self
  have dA' : Derives B truth Λ (A.rename Nat.succ):=hyp (by simp [Λ,Δ])
  have hg : Derives B truth Λ (tagGraph i (.var 1) Z') := by
    rw [show tagGraph i (.var 1) Z'=(tagGraph i (.var 0) Z).rename Nat.succ from rfl]
    exact andLeft dA'
  have hr : Derives B truth Λ (relAt R (.var 0) (.var 1)):=andLeft dK
  have hf : Derives B truth Λ (F.shiftParams.shiftParams.at (.var 0)) := by
    rw [Formula.shiftParams_at_var]
    exact andRight dK
  apply useSequent [tagGraph i (.var 1) Z',relAt R (.var 0) (.var 1),
    F.shiftParams.shiftParams.at (.var 0)]
    (groupChildIntro parity eq cs hS i R F.shiftParams.shiftParams hR hm Z' (.var 1) (.var 0))
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he:a=tagGraph i (.var 1) Z'
  · subst a; exact hg
  · have hh:=ha.resolve_left he
    by_cases he':a=relAt R (.var 0) (.var 1)
    · subst a; exact hr
    · have hh':=hh.resolve_left he'; subst a; exact hf

/-- Full persistent-path transfer to the tagged union. This is an
ordinary finite-source theorem with the original persistence as its
only nonlogical premise. -/
noncomputable def groupedPersistence (parity : GraphParity truth) (eq : Nat)
    (cs : List (Nat×Formula)) (hS : EdgeScope cs) (i : Nat) (R F : Formula)
    (hR : ∀ n∈R.free,n<2) (hm : (i,R)∈cs) :
    Derives B truth [relationPersistent R F]
      (relationPersistent (groupEdge eq cs (.var 0) (.var 1)) (taggedBadTemplate i F)) := by
  unfold relationPersistent
  apply allIntro
  apply mergeDisj
  let P:=relationPersistent R F.shiftParams
  let A:=taggedBadTemplate i F
  let G:=groupEdge eq cs (.var 0) (.var 1)
  have hd:=groupedBadSuccessor (B:=B) parity eq cs hS i R F.shiftParams hR hm (.var 0)
  have hA : taggedBad i F.shiftParams (.var 0)=A:=rfl
  have hG : persistentChild G (taggedBadTemplate i F.shiftParams) (.var 0)=
      .ex (.conj G A.shiftParams) := by
    unfold persistentChild
    rw [relAtGroupEdge _ _ hS,←taggedBadShift]
    rfl
  rw [hA,hG] at hd
  have hP : relationPersistent R F.shiftParams=(relationPersistent R F).rename Nat.succ :=
    (relationPersistentRename R F hR Nat.succ).symm
  rw [hP] at hd
  exact .weaken (by simp [Derives,Sequent.Sub,A,G,relationPersistent]) hd

#print axioms groupedPersistence
end ParameterFreeReaders.Buchholz.ID.Candidates
