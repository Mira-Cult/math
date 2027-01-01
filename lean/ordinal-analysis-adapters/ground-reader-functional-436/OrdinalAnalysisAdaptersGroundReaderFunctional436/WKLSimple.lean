import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLLogic
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Negative.WKLSimple
open L2Logic L2Logic.L2 L2Logic.WKL0 Ground.Negative
open PALogic.Spec.PA (Term)
variable {Leaf : Form→Type}

abbrev zeroAt (X : Nat) : Form := .neg (.mem .zero X)
abbrev edgeAt (X : Nat) : Form :=
  .imp (.lt .zero (.var 0)) (.imp (.or (.mem (left (.var 0)) X) (.mem (right (.var 0)) X)) (.mem (.var 0) X))
abbrev treeAt (X : Nat) : Form := .and (zeroAt X) (edgeAt X)
abbrev reachAt (X : Nat) : Form := .and (.lt (.var 0) (.var 1)) (.mem (.var 1) X)
abbrev subsetAt (X Y : Nat) : Form := .imp (.mem (.var 0) X) (.mem (.var 0) Y)
abbrev noForkAt (X : Nat) : Form := .neg (.and (.mem (left (.var 0)) X) (.mem (right (.var 0)) X))
abbrev localInf (X : Nat) : Form := .all0 0 (.ex0 1 (.and (treeAt X) (reachAt X)))
abbrev localBranchAt (X Y : Nat) : Form := .and (treeAt X) (.and (subsetAt X Y) (.and (noForkAt X) (reachAt X)))
abbrev localBranch (X Y : Nat) : Form := .all0 0 (.ex0 1 (localBranchAt X Y))
abbrev origInf : Form := .and (tree 0) (unbounded 0)
abbrev simpleSentence : Form := .all1 0 (.imp (localInf 0) (.ex1 1 (localBranch 1 0)))

def infFromOrig : ND Leaf [origInf] (localInf 0) := by
  apply ND.all0I (x:=0)
  · intro q h
    have eq:=List.mem_singleton.mp h
    subst q
    decide
  let h : ND Leaf [origInf] origInf := .hypothesis (by simp)
  let reach : ND Leaf [origInf] (.ex0 1 (reachAt 0)) := ND.all0Self h.right
  apply ND.ex0Elim reach
  · have h' : ND Leaf [reachAt 0,origInf] origInf := h.push
    exact ND.ex0Self (ND.pair (ND.pair h'.left.left (ND.all0Self h'.left.right)) (.hypothesis (by simp)))
  · intro q hq
    have eq:=List.mem_singleton.mp hq
    subst q
    decide
  · decide

private def pointRead (q : Form) (hfree : 1∉q.freeNumVars)
    (d : ND Leaf [localBranchAt 1 0,localBranch 1 0] q) : ND Leaf [localBranch 1 0] q := by
  have h : ND Leaf [localBranch 1 0] (.ex0 1 (localBranchAt 1 0)) :=
    ND.all0Self (x:=0) (.hypothesis (by simp))
  apply ND.ex0Elim h d
  · intro r hr
    have eq:=List.mem_singleton.mp hr
    subst r
    decide
  · exact hfree

private def allPointRead (q : Form) (hfree : 1∉q.freeNumVars)
    (d : ND Leaf [localBranchAt 1 0,localBranch 1 0] q) :
    ND Leaf [localBranch 1 0] (.all0 0 q) := by
  apply ND.all0I
  · intro r hr
    have eq:=List.mem_singleton.mp hr
    subst r
    decide
  · exact pointRead q hfree d

def branchFromLocal : ND Leaf [localBranch 1 0] (branch 1 0) := by
  let h : ND Leaf [localBranchAt 1 0,localBranch 1 0] (localBranchAt 1 0) :=
    .hypothesis (by simp)
  have zero : ND Leaf [localBranch 1 0] (zeroAt 1) := pointRead _ (by decide) h.left.left
  have edge : ND Leaf [localBranch 1 0] (.all0 0 (edgeAt 1)) :=
    allPointRead _ (by decide) h.left.right
  have sub : ND Leaf [localBranch 1 0] (subset 1 0) :=
    allPointRead _ (by decide) h.right.left
  have fork : ND Leaf [localBranch 1 0] (noFork 1) :=
    allPointRead _ (by decide) h.right.right.left
  have reach : ND Leaf [localBranch 1 0] (unbounded 1) :=
    allPointRead _ (by decide) (ND.ex0Self h.right.right.right)
  exact ND.pair (ND.pair zero edge) (ND.pair reach (ND.pair sub fork))

def simpleToOriginal : ND Leaf [simpleSentence] WKL0.sentence := by
  apply ND.all1I
  · intro r hr
    have eq:=List.mem_singleton.mp hr
    subst r
    decide
  · apply ND.impI
    let Γ := [origInf,simpleSentence]
    have h : ND Leaf Γ (.imp (localInf 0) (.ex1 1 (localBranch 1 0))) :=
      ND.all1Self (X:=0) (.hypothesis (by simp [Γ]))
    have a : ND Leaf Γ (localInf 0) := ND.weakening (fun q hq=>by
      have eq:=List.mem_singleton.mp hq
      subst q
      simp [Γ]) infFromOrig
    apply ND.ex1Elim (ND.impE h a)
    · exact ND.ex1Self (ND.weakening (fun q hq=>by
        have eq:=List.mem_singleton.mp hq
        subst q
        simp) branchFromLocal)
    · intro q hq
      simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl <;> decide
    · decide

#print axioms simpleToOriginal
end Ground.Negative.WKLSimple

namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 Ground.Negative Ground.Negative.WKLSimple

def actualWKLAsSimplePremise (c : ACA0.Certificate) (p : Form) (h : RCA0.check true c p=true)
    (Γ : List Ty) (e : Env Γ) : SequentCode Γ [simpleSentence] p :=
  compileProof actualRCALeaves
    (.impE (.closed (.impI (abstractWKL (Ground.Negative.checked true c p h)))) simpleToOriginal) Γ e

theorem actualWKLAsSimplePremise_valid (c : ACA0.Certificate) (p : Form) (h : RCA0.check true c p=true)
    (Γ : List Ty) (e : Env Γ) : (actualWKLAsSimplePremise c p h Γ e).Valid e :=
  compileProof_valid _ actualRCALeavesSound _ _ _

#print axioms actualWKLAsSimplePremise
#print axioms actualWKLAsSimplePremise_valid
end Ground.Elementary.Functional
