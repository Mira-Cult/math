import ParameterFreeReadersCoding.GroupedPersistence
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open PRSource (GraphParity)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relAt relationPersistent relationFailure)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND
  (Derives hyp weaken negIntro)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Ordinary leastness excludes a supplied persistent bad predicate
in any legal predecessor relation, even when that predicate uses
later row parameters. -/
def excludePersistent {Γ : Sequent} (level : Nat) (R Bad : Formula) (z : NTerm)
    (hR : R.lower level) (hB : B.operator level=ParameterFreeReaders.Buchholz.ID.ND.relationOperator level R)
    (hi : level<B.operators.length)
    (hM : Derives B truth Γ (.row level z true))
    (hp : Derives B truth Γ (relationPersistent R Bad)) :
    Derives B truth Γ (Bad.at z).neg := by
  have d:=StandardProof.least (B:=B) (truth:=truth) level Bad.neg z hi
  rw [show B.closureFailure level Bad.neg=(relationPersistent R Bad).neg from by
    rw [←relationFailure level R Bad hB hR,Formula.neg_neg]]
    at d
  have e : Bad.neg.at z=(Bad.at z).neg := Formula.neg_subst _ _
  rw [e] at d
  apply useSequent [.row level z true,relationPersistent R Bad]
    (.weaken (by simp [Sequent.Sub,Formula.neg]) d)
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he:a=.row level z true
  · subst a; exact hM
  · have h:=ha.resolve_left he; subst a; exact hp

/-- Actual full-language grouped leastness: from a component's
persistence proof, no member of its tagged grouped row is bad. -/
noncomputable def groupedLeast (parity : GraphParity truth) (eq level i : Nat)
    (cs : List (Nat×Formula)) (hS : EdgeScope cs) (R Bad : Formula)
    (hR : ∀ n∈R.free,n<2) (hm : (i,R)∈cs)
    (hLow : ∀ c∈cs,c.2.lower level)
    (hB : B.operator level=groupOperator eq level cs) (hi : level<B.operators.length)
    (u : NTerm) :
    Derives B truth [taggedMember level i u,relationPersistent R Bad] (Bad.at u).neg := by
  apply withGraph parity tagPairPR [.num i,u] rfl
  rw [Formula.neg_rename,sourceAtRename,←Formula.shiftParams]
  simp only [List.map_cons,List.map_nil,taggedMemberRename,relationPersistentRename _ _ hR]
  let U:=u.rename Nat.succ
  let C:=tagGraph i U (.var 0)
  let M:=taggedMember level i U
  let P:=relationPersistent R Bad.shiftParams
  let Γ:=[C,M,P]
  change Derives B truth Γ (Bad.shiftParams.at U).neg
  let G:=groupEdge eq cs (.var 0) (.var 1)
  let H:=taggedBadTemplate i Bad.shiftParams
  have hG : G.lower level:=rowSupportLower _ _ _ (groupEdgeSupport eq cs _ _ _ (fun c hc=>lowerRowSupport _ _ (hLow c hc))) (fun _ h=>h)
  have hGP : Derives B truth Γ (relationPersistent G H) := by
    apply useSequent [P] (groupedPersistence parity eq cs hS i R Bad.shiftParams hR hm)
    intro f hf; have h:=List.mem_singleton.mp hf; subst f
    exact hyp (by simp [Γ,C,M,P])
  have hRow : Derives B truth Γ (.row level (.var 0) true) :=
    taggedMemberRead level i U (.var 0) (hyp (by simp [Γ,C,M,P])) (hyp List.mem_cons_self)
  have hNo : Derives B truth Γ (H.at (.var 0)).neg :=
    excludePersistent level G H (.var 0) hG hB hi hRow hGP
  rw [show H.at (.var 0)=taggedBad i Bad.shiftParams (.var 0) from taggedBadTemplateAt _ _ _] at hNo
  apply negIntro (q:=taggedBad i Bad.shiftParams (.var 0))
  · exact taggedBadIntro i Bad.shiftParams (.var 0) U
      (hyp (by simp [Γ,C,M,P])) (hyp List.mem_cons_self)
  · exact weaken (by simp [Sequent.Sub] <;> grind) hNo

#print axioms groupedLeast
end ParameterFreeReaders.Buchholz.ID.Candidates
