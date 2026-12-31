import ParameterFreeReadersCoding.TaggedRowIntro
import ParameterFreeReadersCoding.AliasAnalyticSupport
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relAt)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND
  (Derives hyp existsElim existsIntro andIntro andLeft andRight)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- One edge component, with actual pair outputs for both endpoints.
The original binary predicate is placed under its two numerical binders. -/
def tagEdge (i : Nat) (R : Formula) (a b : NTerm) : Formula :=
  .ex (.ex (.conj (tagGraph i (.var 0) (a.rename (fun k=>k+2)))
    (.conj (tagGraph i (.var 1) (b.rename (fun k=>k+2))) R)))

theorem tagEdgeSubst (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (a b : NTerm) (σ : Nat→NTerm) :
    (tagEdge i R a b).subst σ=tagEdge i R (a.subst σ) (b.subst σ) := by
  unfold tagEdge
  simp only [Formula.subst,tagGraphSubst]
  have h : R.subst (subLift (subLift σ))=R := by
    calc
      _=R.subst NTerm.var := by
        apply Formula.subst_congr
        intro n hn
        have hl:=hR n hn
        have he:n=0 ∨ n=1:=by omega
        rcases he with rfl|rfl <;> rfl
      _=R:=Formula.subst_var R
  rw [h]
  have hT (t : NTerm) : (t.rename (fun k=>k+2)).subst (subLift (subLift σ))=
      (t.subst σ).rename (fun k=>k+2) := by
    cases t with
    | var n=>cases he:σ n <;> simp [NTerm.subst,NTerm.rename,subLift,he]
    | shifted n k=>cases he:σ n <;> simp [NTerm.subst,NTerm.rename,subLift,NTerm.add,he]
    | num n=>rfl
  rw [hT a,hT b]
  rfl

theorem tagEdgeRename (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (a b : NTerm) (r : Nat→Nat) :
    (tagEdge i R a b).rename r=tagEdge i R (a.rename r) (b.rename r) := by
  rw [Formula.rename_as_subst,tagEdgeSubst _ _ hR,NTerm.rename_as_subst,NTerm.rename_as_subst]

theorem tagEdgeFirst (i : Nat) (R : Formula) (a b x : NTerm) :
    ((Formula.ex (.conj (tagGraph i (.var 0) (a.rename (fun k=>k+2)))
      (.conj (tagGraph i (.var 1) (b.rename (fun k=>k+2))) R)))).at x =
    .ex (.conj (tagGraph i (.var 0) (a.rename Nat.succ))
      (.conj (tagGraph i (x.rename Nat.succ) (b.rename Nat.succ)) (R.subst (subLift (argSub x))))) := by
  cases a <;> cases b <;> cases x <;> rfl

theorem tagEdgeSecond (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (a b x y : NTerm) :
    (Formula.conj (tagGraph i (.var 0) (a.rename Nat.succ))
      (.conj (tagGraph i (x.rename Nat.succ) (b.rename Nat.succ)) (R.subst (subLift (argSub x))))).at y =
      .conj (tagGraph i y a) (.conj (tagGraph i x b) (relAt R y x)) := by
  have h : (R.subst (subLift (argSub x))).at y=relAt R y x := by
    unfold Formula.at relAt
    rw [Formula.subst_comp]
    apply Formula.subst_congr
    intro n hn
    have hl:=hR n hn
    have he:n=0 ∨ n=1:=by omega
    rcases he with rfl|rfl
    · rfl
    · cases x <;> cases y <;> rfl
  rw [show (Formula.conj (tagGraph i (.var 0) (a.rename Nat.succ))
      (.conj (tagGraph i (x.rename Nat.succ) (b.rename Nat.succ)) (R.subst (subLift (argSub x))))).at y =
      .conj (tagGraph i y a) (.conj (tagGraph i x b) ((R.subst (subLift (argSub x))).at y)) by
        cases a <;> cases b <;> cases x <;> cases y <;> rfl]
  rw [h]

def tagEdgeIntro {Γ : Sequent} (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2)
    (a b x y : NTerm) (h1 : Derives B truth Γ (tagGraph i y a))
    (h2 : Derives B truth Γ (tagGraph i x b)) (h3 : Derives B truth Γ (relAt R y x)) :
    Derives B truth Γ (tagEdge i R a b) := by
  unfold tagEdge
  apply existsIntro x
  rw [tagEdgeFirst]
  apply existsIntro y
  rw [tagEdgeSecond _ _ hR]
  exact andIntro h1 (andIntro h2 h3)

-- The finite disjunction of all tagged components has no extra
-- witnesses outside its supplied component roster.
def finiteDisj (eq : Nat) : List Formula→Formula
  | []=>.arith eq [.num 0,.num 0] false
  | F::Fs=>.disj F (finiteDisj eq Fs)

theorem finiteDisjSubst (eq : Nat) (Fs : List Formula) (σ : Nat→NTerm) :
    (finiteDisj eq Fs).subst σ=finiteDisj eq (Fs.map (fun F=>F.subst σ)) := by
  induction Fs <;> simp_all [finiteDisj,Formula.subst,NTerm.subst]

theorem finiteDisjSupport (eq : Nat) (Fs : List Formula) (P : Nat→Prop)
    (h : ∀ F∈Fs,rowSupport P F) : rowSupport P (finiteDisj eq Fs) := by
  induction Fs with
  | nil=>trivial
  | cons F Fs ih=>exact ⟨h F List.mem_cons_self,ih (fun G hg=>h G (List.mem_cons_of_mem _ hg))⟩

#print axioms tagEdgeIntro
end ParameterFreeReaders.Buchholz.ID.Candidates
