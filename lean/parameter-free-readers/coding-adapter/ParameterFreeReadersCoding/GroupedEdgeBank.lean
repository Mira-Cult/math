import ParameterFreeReadersCoding.TaggedEdgeElim
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relAt relationOperator)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives allElim impElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def groupEdge (eq : Nat) (cs : List (Nat×Formula)) (a b : NTerm) : Formula :=
  finiteDisj eq (cs.map (fun c=>tagEdge c.1 c.2 a b))

def EdgeScope (cs : List (Nat×Formula)) : Prop :=
  ∀ c∈cs,∀ n∈c.2.free,n<2

theorem groupEdgeSubst (eq : Nat) (cs : List (Nat×Formula)) (h : EdgeScope cs)
    (a b : NTerm) (σ : Nat→NTerm) :
    (groupEdge eq cs a b).subst σ=groupEdge eq cs (a.subst σ) (b.subst σ) := by
  simp only [groupEdge,finiteDisjSubst,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro c hc
  exact tagEdgeSubst _ _ (h c hc) _ _ _

theorem groupEdgeRename (eq : Nat) (cs : List (Nat×Formula)) (h : EdgeScope cs)
    (a b : NTerm) (r : Nat→Nat) :
    (groupEdge eq cs a b).rename r=groupEdge eq cs (a.rename r) (b.rename r) := by
  rw [Formula.rename_as_subst,groupEdgeSubst _ _ h,NTerm.rename_as_subst,NTerm.rename_as_subst]

theorem groupEdgeScope (eq : Nat) (cs : List (Nat×Formula)) (h : EdgeScope cs) :
    ∀ n∈(groupEdge eq cs (.var 0) (.var 1)).free,n<2 := by
  apply _root_.ParameterFreeReaders.Buchholz.ID.ND.formulaBoundBySubst
  rw [groupEdgeSubst _ _ h]
  rfl

def groupOperator (eq level : Nat) (cs : List (Nat×Formula)) : Formula :=
  relationOperator level (groupEdge eq cs (.var 0) (.var 1))

theorem groupOperatorAt (eq level : Nat) (cs : List (Nat×Formula)) (h : EdgeScope cs) (z : NTerm) :
    (groupOperator eq level cs).at z =
      .all (ND.imp (groupEdge eq cs (.var 0) (z.rename Nat.succ)) (.row level (.var 0) true)) := by
  simp only [groupOperator,relationOperator,Formula.at,Formula.subst,Formula.neg_subst,groupEdgeSubst _ _ h]
  cases z <;> rfl

theorem tagEdgeSupport (i : Nat) (R : Formula) (a b : NTerm) (P : Nat→Prop)
    (h : rowSupport P R) : rowSupport P (tagEdge i R a b) := ⟨trivial,trivial,h⟩

theorem groupEdgeSupport (eq : Nat) (cs : List (Nat×Formula)) (a b : NTerm)
    (P : Nat→Prop) (h : ∀ c∈cs,rowSupport P c.2) : rowSupport P (groupEdge eq cs a b) := by
  apply finiteDisjSupport
  intro F hf
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hf
  exact tagEdgeSupport _ _ _ _ _ (h c hc)

theorem rowSupportLower (P : Nat→Prop) (i : Nat) (F : Formula) (h : rowSupport P F)
    (hP : ∀ j,P j→j<i) : F.lower i := by
  induction F with
  | arith=>trivial
  | row=>exact hP _ h
  | conj F G ih jh | disj F G ih jh=>exact ⟨ih h.1,jh h.2⟩
  | all F ih | ex F ih=>exact ih h

theorem lowerRowSupport (i : Nat) (F : Formula) (h : F.lower i) :
    rowSupport (fun j=>j<i) F := by
  induction F <;> simp_all [rowSupport,Formula.lower]

theorem groupOperatorPos (eq level : Nat) (cs : List (Nat×Formula))
    (h : ∀ c∈cs,c.2.lower level) : (groupOperator eq level cs).pos level := by
  have hh : rowSupport (fun j=>j<level) (groupEdge eq cs (.var 0) (.var 1)):=by
    apply groupEdgeSupport
    intro c hc
    exact lowerRowSupport _ _ (h c hc)
  exact ⟨Formula.lower_pos _ _ ((Formula.lower_neg _ _).mpr
    (rowSupportLower _ _ _ hh (fun _ he=>he))),Or.inr ⟨rfl,rfl⟩⟩

/-- Source progress readback for the original component. -/
def componentProgress (level i : Nat) (R : Formula) (u : NTerm) : Formula :=
  .all (ND.imp (relAt R (.var 0) (u.rename Nat.succ)) (taggedMember level i (.var 0)))

theorem relAtRename (R : Formula) (hR : ∀ n∈R.free,n<2) (a b : NTerm) (r : Nat→Nat) :
    (relAt R a b).rename r=relAt R (a.rename r) (b.rename r) := by
  unfold relAt
  rw [Formula.rename_as_subst,Formula.subst_comp]
  apply Formula.subst_congr
  intro n hn
  have h:=hR n hn
  have he:n=0 ∨ n=1:=by omega
  rcases he with rfl|rfl <;> exact (NTerm.rename_as_subst _ _).symm

theorem relAtSubst (R : Formula) (hR : ∀ n∈R.free,n<2) (a b : NTerm) (σ : Nat→NTerm) :
    (relAt R a b).subst σ=relAt R (a.subst σ) (b.subst σ) := by
  unfold relAt
  rw [Formula.subst_comp]
  apply Formula.subst_congr
  intro n hn
  have h:=hR n hn
  have he:n=0 ∨ n=1:=by omega
  rcases he with rfl|rfl <;> rfl

theorem componentProgressRename (level i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (u : NTerm) (r : Nat→Nat) :
    (componentProgress level i R u).rename r=componentProgress level i R (u.rename r) := by
  simp only [componentProgress,Formula.rename,ND.imp,Formula.neg_rename,relAtRename _ hR,taggedMemberRename]
  cases u <;> rfl

def componentProgressRead {Γ : Sequent} (level i : Nat) (R : Formula)
    (hR : ∀ n∈R.free,n<2) (u y : NTerm)
    (d : Derives B truth Γ (componentProgress level i R u))
    (hE : Derives B truth Γ (relAt R y u)) : Derives B truth Γ (taggedMember level i y) := by
  have h:=allElim y d
  have e : (ND.imp (relAt R (.var 0) (u.rename Nat.succ)) (taggedMember level i (.var 0))).at y =
      ND.imp (relAt R y u) (taggedMember level i y) := by
    have hr : (u.rename Nat.succ).subst (argSub y)=u := by rw [NTerm.rename_subst]; exact NTerm.subst_var _
    rw [show (ND.imp (relAt R (.var 0) (u.rename Nat.succ)) (taggedMember level i (.var 0))).at y =
        ND.imp ((relAt R (.var 0) (u.rename Nat.succ)).subst (argSub y))
          ((taggedMember level i (.var 0)).at y) from by simp [ND.imp,Formula.at,Formula.subst,Formula.neg_subst]]
    rw [relAtSubst _ hR _ _ _,hr,taggedMemberAt]
    rfl
  rw [e] at h
  exact impElim h hE

#print axioms groupOperatorPos
#print axioms componentProgressRead
end ParameterFreeReaders.Buchholz.ID.Candidates
