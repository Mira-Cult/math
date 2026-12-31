import ParameterFreeReadersCoding.GroupedClosureProof
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relAt relationPersistent)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND
  (Derives hyp allElim orElim contradiction existsIntro andIntro weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- The component bad set is empty outside its tag. Here F is unary
with ambient parameters; its distinguished argument is bound by ex. -/
def taggedBad (i : Nat) (F : Formula) (z : NTerm) : Formula :=
  .ex (.conj (tagGraph i (.var 0) (z.rename Nat.succ)) F)

def taggedBadTemplate (i : Nat) (F : Formula) : Formula :=
  taggedBad i F.shiftParams (.var 0)

theorem taggedBadTemplateAt (i : Nat) (F : Formula) (z : NTerm) :
    (taggedBadTemplate i F).at z=taggedBad i F z := by
  unfold taggedBadTemplate taggedBad Formula.at Formula.shiftParams
  simp only [Formula.subst,tagGraphSubst,Formula.rename_subst]
  have h : subLift (argSub z) ∘ renLift Nat.succ=NTerm.var := by
    funext n; cases n <;> rfl
  rw [h,Formula.subst_var]
  rfl

theorem taggedBadRename (i : Nat) (F : Formula) (z : NTerm) (r : Nat→Nat) :
    (taggedBad i F z).rename r=taggedBad i (F.rename (renLift r)) (z.rename r) := by
  simp only [taggedBad,Formula.rename,tagGraphRename]
  cases z <;> rfl

theorem taggedBadShift (i : Nat) (F : Formula) :
    (taggedBadTemplate i F).shiftParams=taggedBadTemplate i F.shiftParams := by
  unfold Formula.shiftParams taggedBadTemplate
  rw [taggedBadRename]
  have h : F.shiftParams.rename (renLift (renLift Nat.succ)) =
      (F.rename (renLift Nat.succ)).shiftParams := by
    unfold Formula.shiftParams
    rw [Formula.rename_comp,Formula.rename_comp]
    congr 1
    funext n
    cases n <;> rfl
  rw [h]
  rfl

def taggedBadIntro {Γ : Sequent} (i : Nat) (F : Formula) (z v : NTerm)
    (hg : Derives B truth Γ (tagGraph i v z)) (hf : Derives B truth Γ (F.at v)) :
    Derives B truth Γ (taggedBad i F z) := by
  unfold taggedBad
  apply existsIntro v
  have he : ((Formula.conj (tagGraph i (.var 0) (z.rename Nat.succ)) F)).at v =
      .conj (tagGraph i v z) (F.at v) := by cases z <;> cases v <;> rfl
  rw [he]
  exact andIntro hg hf

def persistentChild (R F : Formula) (u : NTerm) : Formula :=
  .ex (.conj (relAt R (.var 0) (u.rename Nat.succ)) F)

theorem persistentAt (R F : Formula) (hR : ∀ n∈R.free,n<2) (u : NTerm) :
    ((Formula.disj (.ex (.conj R F.shiftParams)) F.neg)).at u=
      .disj (persistentChild R F u) (F.at u).neg := by
  unfold persistentChild
  simp only [Formula.at,Formula.subst,Formula.neg_subst]
  have h1 : R.subst (subLift (argSub u))=relAt R (.var 0) (u.rename Nat.succ) := by
    unfold relAt
    apply Formula.subst_congr
    intro n hn
    have hl:=hR n hn
    have he:n=0 ∨ n=1:=by omega
    rcases he with rfl|rfl <;> rfl
  have h2 : F.shiftParams.subst (subLift (argSub u))=F := by
    unfold Formula.shiftParams
    rw [Formula.rename_subst]
    have he : subLift (argSub u) ∘ renLift Nat.succ=NTerm.var := by
      funext n
      cases n <;> rfl
    rw [he,Formula.subst_var]
  rw [h1,h2]

def persistentRead {Γ : Sequent} (R F : Formula) (hR : ∀ n∈R.free,n<2) (u : NTerm)
    (h : Derives B truth Γ (relationPersistent R F)) (hb : Derives B truth Γ (F.at u)) :
    Derives B truth Γ (persistentChild R F u) := by
  have d:=allElim u h
  rw [persistentAt _ _ hR] at d
  apply orElim d
  · exact hyp List.mem_cons_self
  · exact contradiction (weaken (by simp [Sequent.Sub] <;> grind) hb) (hyp List.mem_cons_self)

#print axioms taggedBadIntro
#print axioms persistentRead
end ParameterFreeReaders.Buchholz.ID.Candidates
