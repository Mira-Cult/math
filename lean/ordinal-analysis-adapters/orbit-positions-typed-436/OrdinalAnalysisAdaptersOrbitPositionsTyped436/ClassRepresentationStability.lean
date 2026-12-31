import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ClassRepresentationRules
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
universe u v
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {a b : Ty} {l : List Ty}

theorem projectTerm (r : Tm g Δ Γ (record l)) (j : Field l a) (h : ∀ b ∈ l,Graded g Δ b .star) :
    (project r j h).term = .app (.spec r.term a) (fieldHandler (Γ:=Γ) j h).term := by
  change Term.app ((r.spec a (h a j.member)).cast (recordPlug l a)).term _ = _
  exact congrArg (fun t=>Term.app t (fieldHandler (Γ:=Γ) j h).term) (castTerm _ _)

theorem projectConv {r s : Tm g Δ Γ (record l)} (p : PureConv r.term s.term) (j : Field l a)
    (h : ∀ b ∈ l,Graded g Δ b .star) : PureConv (project r j h).term (project s j h).term := by
  rw [projectTerm,projectTerm]
  exact (p.spec a).appL (fieldHandler (Γ:=Γ) j h).pure

theorem plTopConv {p q : Tm g Δ Γ PL} (e : PureConv p.term q.term) : PureConv (plTop p).term (plTop q).term :=
  projectConv e (.next (.first _ _)) plFieldsG
theorem plBankConv {p q : Tm g Δ Γ PL} (e : PureConv p.term q.term) : PureConv (plBank p).term (plBank q).term :=
  projectConv e (.first _ _) plFieldsG

theorem wApplyTerm {P A : Ty} (w : Tm g Δ Γ W) (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star)
    (ha : Graded g Δ A .star) : (wApply w m hp ha).term = .app (.spec (.spec w.term P) A) m.term := by
  unfold wApply
  simp only [Tm.app,castTerm,Tm.spec]

theorem wApplyConv {P A : Ty} {w v : Tm g Δ Γ W} (h : PureConv w.term v.term)
    (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) :
    PureConv (wApply w m hp ha).term (wApply v m hp ha).term := by
  rw [wApplyTerm,wApplyTerm]
  exact ((h.spec P).spec A).appL m.pure

namespace Abstract
open NativeLongAsk.ParametricPR.Typed (cn)
open NativeQuery.NativeSelectedSemantics (NumRep)
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) (sys : Occurrences I lt g) [DecidableEq I] [DecidableRel lt]

theorem localConv (b : I) (o : sys.Occ) {p q : ClosedTm g PL} (h : PureConv p.term q.term) (t : ClassTree wf b) :
    LocalRep wf sys b o p t ↔ LocalRep wf sys b o q t := by
  induction o using (occurrenceWF sys wf).induction generalizing p q with
  | h o ih =>
    rw [localEq wf sys,localEq wf sys]
    by_cases e : sys.tag o=b
    · simp only [e,ite_true]
      exact treeConv wf sys (plTopConv h) t
    · simp only [e,ite_false]
      by_cases e' : lt b (sys.tag o)
      · simp only [e',dite_true]
        apply forall_congr'
        intro k
        apply imp_congr_right
        intro hk
        apply ih (sys.child o b e') (sys.childLess o b e')
        exact wApplyConv ((plBankConv h).appL k.pure) (sys.package _) (PLG _ _) (LG _ _)
      · simp [e']

theorem globalConv (b : I) {x y : ClosedTm g W} (h : PureConv x.term y.term) (t : ClassTree wf b) :
    GlobalRep wf sys b x t ↔ GlobalRep wf sys b y t := by
  rw [globalEq wf sys,globalEq wf sys]
  exact ⟨fun p o ho=>(localConv wf sys b o (wApplyConv h (sys.package o) (PLG _ _) (LG _ _)) t).mp (p o ho),
    fun p o ho=>(localConv wf sys b o (wApplyConv h (sys.package o) (PLG _ _) (LG _ _)) t).mpr (p o ho)⟩

theorem rawReclassRep {a b : I} (inc : ∀ x,lt x a→lt x b)
    (t : RawTree {x : I // lt x a} (fun x=>ClassTree wf x.val)) (x : ClosedTm g L) :
    rawRep wf sys b (fun c _=>representations wf sys c) (t.reclass wf inc) x ↔
      rawRep wf sys a (fun c _=>representations wf sys c) t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [RawTree.reclass]
    change (∃ y : ClosedTm g L,PureConv x.term (lSucc y).term ∧ rawRep wf sys b (fun c _=>representations wf sys c) (t.reclass wf inc) y) ↔
      ∃ y : ClosedTm g L,PureConv x.term (lSucc y).term ∧ rawRep wf sys a (fun c _=>representations wf sys c) t y
    simp only [ih]
  | num f ih =>
    rw [RawTree.reclass]
    change (∃ y : ClosedTm g (.arr CN L),PureConv x.term (lNum y).term ∧ ∀ n (k : ClosedTm g CN),NumRep n k.term→rawRep wf sys b (fun c _=>representations wf sys c) ((f n).reclass wf inc) (y.app k)) ↔
      ∃ y : ClosedTm g (.arr CN L),PureConv x.term (lNum y).term ∧ ∀ n (k : ClosedTm g CN),NumRep n k.term→rawRep wf sys a (fun c _=>representations wf sys c) (f n) (y.app k)
    simp only [ih]
  | high i f ih =>
    rw [RawTree.reclass]
    change (∃ k : ClosedTm g CN, ∃ y : ClosedTm g (.arr W L),NumRep (sys.label i.val) k.term ∧ PureConv x.term (lHigh k y).term ∧
      ∀ t w,GlobalRep wf sys i.val w t → rawRep wf sys b (fun c _=>representations wf sys c) ((f t).reclass wf inc) (y.app w)) ↔
      ∃ k : ClosedTm g CN, ∃ y : ClosedTm g (.arr W L),NumRep (sys.label i.val) k.term ∧ PureConv x.term (lHigh k y).term ∧
      ∀ t w,GlobalRep wf sys i.val w t → rawRep wf sys a (fun c _=>representations wf sys c) (f t) (y.app w)
    simp only [ih]

/-- Cumulative class representations use the identical smaller-domain
global relation, rather than a hidden coercion or cardinal assumption. -/
theorem reclassRep {a b : I} (inc : ∀ x,lt x a→lt x b) (t : ClassTree wf a) (x : ClosedTm g L) :
    TreeRep wf sys b x (ClassTree.reclass wf inc t) ↔ TreeRep wf sys a x t := by
  rw [treeRaw wf sys,treeRaw wf sys,ClassTree.reclass,ClassTree.unrollRoll]
  exact rawReclassRep wf sys inc _ _

#print axioms localConv
#print axioms globalConv
#print axioms reclassRep
end Abstract
end NativeLongAsk.IterativeCollapseTerms
