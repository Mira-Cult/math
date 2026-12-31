import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ClassRepresentations
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeExistentialReductions
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
universe u v
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeLongAsk.ParametricPR.Typed (cn cnTerm)
open NativeQuery.NativeSelectedSemantics (NumRep canonicalNumRep)
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat}
variable (sys : Occurrences I lt g) [DecidableEq I] [DecidableRel lt]

abbrev TreeRep (b : I) := (representations wf sys b).tree
abbrev LocalRep (b : I) := (representations wf sys b).localRep
abbrev GlobalRep (b : I) := (representations wf sys b).global

theorem treeRaw (b : I) (x : ClosedTm g L) (t : ClassTree wf b) :
    TreeRep wf sys b x t ↔ rawRep wf sys b (fun c _=>representations wf sys c) (t.unroll wf) x := by
  unfold TreeRep
  rw [representationsEq wf sys b]
  rfl

theorem repZeroIff (b : I) (x : ClosedTm g L) :
    TreeRep wf sys b x (ClassTree.zero wf b) ↔ PureConv x.term (lZero (g:=g) (Δ:=[]) (Γ:=[])).term := by
  rw [treeRaw wf sys,ClassTree.zero,ClassTree.unrollRoll]
  rfl

theorem repSuccIff (b : I) (x : ClosedTm g L) (t : ClassTree wf b) :
    TreeRep wf sys b x (ClassTree.succ wf t) ↔ ∃ y : ClosedTm g L,
      PureConv x.term (lSucc y).term ∧ TreeRep wf sys b y t := by
  rw [treeRaw wf sys,ClassTree.succ,ClassTree.unrollRoll]
  simp only [rawRep]
  apply exists_congr
  intro y
  rw [treeRaw wf sys]
  rfl

theorem repNumIff (b : I) (x : ClosedTm g L) (t : Nat→ClassTree wf b) :
    TreeRep wf sys b x (ClassTree.num wf t) ↔ ∃ f : ClosedTm g (.arr CN L),
      PureConv x.term (lNum f).term ∧ ∀ n (k : ClosedTm g CN),NumRep n k.term → TreeRep wf sys b (f.app k) (t n) := by
  rw [treeRaw wf sys,ClassTree.num,ClassTree.unrollRoll]
  simp only [rawRep]
  apply exists_congr
  intro y
  simp only [treeRaw wf sys]
  rfl

theorem repHighIff {a b : I} (h : lt b a) (x : ClosedTm g L) (t : ClassTree wf b→ClassTree wf a) :
    TreeRep wf sys a x (ClassTree.high wf h t) ↔ ∃ k : ClosedTm g CN, ∃ f : ClosedTm g (.arr W L),
      NumRep (sys.label b) k.term ∧ PureConv x.term (lHigh k f).term ∧
      ∀ u w,GlobalRep wf sys b w u → TreeRep wf sys a (f.app w) (t u) := by
  rw [treeRaw wf sys,ClassTree.high,ClassTree.unrollRoll]
  simp only [rawRep]
  apply exists_congr
  intro k
  apply exists_congr
  intro y
  simp only [treeRaw wf sys]
  rfl

theorem localEq (b : I) (o : sys.Occ) (p : ClosedTm g PL) (t : ClassTree wf b) :
    LocalRep wf sys b o p t ↔ if sys.tag o=b then TreeRep wf sys b (plTop p) t
      else if h : lt b (sys.tag o) then
        let c := sys.child o b h
        ∀ k : ClosedTm g CN,NumRep (sys.label b) k.term →
          let q := wApply ((plBank p).app k) (sys.package c) (PLG _ _) (LG _ _)
          LocalRep wf sys b c q t
      else False := by
  unfold LocalRep TreeRep
  rw [representationsEq wf sys b]
  change localAt wf sys b (treeRep wf sys b (fun c _=>representations wf sys c)) o p t ↔ _
  conv => lhs; unfold localAt; rw [WellFounded.fix_eq]
  rfl

theorem globalEq (b : I) (w : ClosedTm g W) (t : ClassTree wf b) :
    GlobalRep wf sys b w t ↔ ∀ o,sys.contains o b → LocalRep wf sys b o
      (wApply w (sys.package o) (PLG _ _) (LG _ _)) t := by
  unfold GlobalRep LocalRep
  rw [representationsEq wf sys b]
  rfl

theorem treeConv {b : I} {x y : ClosedTm g L} (h : PureConv x.term y.term) (t : ClassTree wf b) :
    TreeRep wf sys b x t ↔ TreeRep wf sys b y t := by
  rw [treeRaw wf sys,treeRaw wf sys]
  generalize t.unroll wf = tree
  cases tree <;> simp only [rawRep]
  · exact ⟨fun p=>.trans h.symm p,fun p=>.trans h p⟩
  · exact ⟨fun ⟨f,hf,hr⟩=>⟨f,.trans h.symm hf,hr⟩,fun ⟨f,hf,hr⟩=>⟨f,.trans h hf,hr⟩⟩
  · exact ⟨fun ⟨f,hf,hr⟩=>⟨f,.trans h.symm hf,hr⟩,fun ⟨f,hf,hr⟩=>⟨f,.trans h hf,hr⟩⟩
  · exact ⟨fun ⟨k,f,hk,hf,hr⟩=>⟨k,f,hk,.trans h.symm hf,hr⟩,fun ⟨k,f,hk,hf,hr⟩=>⟨k,f,hk,.trans h hf,hr⟩⟩

theorem repZero (b : I) : TreeRep wf sys b lZero (ClassTree.zero wf b) := (repZeroIff wf sys b _).mpr (.refl _)
theorem repSucc {b : I} {x : ClosedTm g L} {t : ClassTree wf b} (h : TreeRep wf sys b x t) :
    TreeRep wf sys b (lSucc x) (ClassTree.succ wf t) := (repSuccIff wf sys b _ t).mpr ⟨x,.refl _,h⟩
theorem repNum {b : I} {f : ClosedTm g (.arr CN L)} {t : Nat→ClassTree wf b}
    (h : ∀ n (k : ClosedTm g CN),NumRep n k.term → TreeRep wf sys b (f.app k) (t n)) : TreeRep wf sys b (lNum f) (ClassTree.num wf t) :=
  (repNumIff wf sys b _ _).mpr ⟨f,.refl _,h⟩
theorem repHigh {a b : I} (h : lt b a) {k : ClosedTm g CN} {f : ClosedTm g (.arr W L)} {t : ClassTree wf b→ClassTree wf a}
    (hk : NumRep (sys.label b) k.term) (hf : ∀ u w,GlobalRep wf sys b w u → TreeRep wf sys a (f.app w) (t u)) :
    TreeRep wf sys a (lHigh k f) (ClassTree.high wf h t) := (repHighIff wf sys h _ _).mpr ⟨k,f,hk,.refl _,hf⟩

#print axioms repHighIff
#print axioms localEq
#print axioms globalEq
#print axioms treeConv
end NativeLongAsk.IterativeCollapseTerms.Abstract
