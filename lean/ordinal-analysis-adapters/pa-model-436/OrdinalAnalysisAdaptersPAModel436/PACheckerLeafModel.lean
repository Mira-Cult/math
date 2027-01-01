import OrdinalAnalysisAdaptersPAModel436.PACheckerRuleModel

/-! Exact original PA axiom-row constructors in arbitrary PRA models.
Each parameter is a literal numerical canonical syntax code. Capture and
freshness guards are the actual separate PR tests; no truth assumption
about the interpreted formula is included. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local irreducible] formHeightPR termHeightPR formValidPR termValidPR safePR freePR formSubPR
attribute [local simp] Equations.zero rowFld htModel rawModel taggedModel binModel formOKModel termOKModel constE sndPair fstPair

abbrev impN (a b : M) := pairN (lit 3) (pairN a b)
abbrev negN (a : M) := pairN (lit 4) a
abbrev allN (x a : M) := pairN (lit 5) (pairN x a)
abbrev eqN (a b : M) := pairN (lit 0) (pairN a b)
abbrev ltN (a b : M) := pairN (lit 1) (pairN a b)
abbrev varN (x : M) := pairN (lit 0) x
abbrev zeroN : M := pairN (lit 1) Z
abbrev succN (a : M) := pairN (lit 2) a
abbrev addN (a b : M) := pairN (lit 3) (pairN a b)
abbrev mulN (a b : M) := pairN (lit 4) (pairN a b)
abbrev orN (a b : M) := impN (negN a) b
abbrev andN (a b : M) := negN (impN a (negN b))
abbrev iffN (a b : M) := andN (impN a b) (impN b a)
abbrev substN (p x t : M) := at2 formSubPR p (pairN x t)

@[local simp] theorem substE {k : Nat} (p x t : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (subst p x t) v=substN (Aperture.PRA.eval p v) (Aperture.PRA.eval x v) (Aperture.PRA.eval t v) := by rw [subst,twoE,pairE]
@[local simp] theorem safeE {k : Nat} (p x t : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (safe p x t) v=at2 safePR (Aperture.PRA.eval p v) (pairN (Aperture.PRA.eval x v) (Aperture.PRA.eval t v)) := by rw [safe,twoE,pairE]
@[local simp] theorem freshE {k : Nat} (p x : PR k) (v : Fin k→M) :
    Aperture.PRA.eval (fresh p x) v≠Z ↔ at2 freePR (Aperture.PRA.eval p v) (Aperture.PRA.eval x v)=Z := by
  rw [fresh,negBit,chooseE,twoE,constE,Equations.zero]
  by_cases h : at2 freePR (Aperture.PRA.eval p v) (Aperture.PRA.eval x v)=Z
  · rw [h,condZ];exact ⟨fun _=>rfl,fun _=>Equations.nz _⟩
  · rw [condNZ h];simp [h]

private theorem leafModel (tag : Nat) (w : List M) (g : List (PR 2)) (p : PR 2)
    (h : ∀ a∈g, Aperture.PRA.eval a (rowVec tag w)≠Z) :
    Aperture.PRA.eval (leaf w.length g p) (rowVec tag w)=pairN (S Z) (Aperture.PRA.eval p (rowVec tag w)) := by
  unfold leaf
  have e := checkedModel tag w (at1 (tablePR step) (parentCode tag w)) g (constant 1) p h
  rw [constE] at e
  exact e

attribute [local simp] imp neg all eq lt disj conj iff var zero succ

theorem k1Row (p q : M) (h0: at1 formValidPR p=S Z) (h1: at1 formValidPR q=S Z) :
    at1 rows (parentCode 2 [p,q])=pairN (S Z) (impN (G p) (impN (G q) (G p))) := by
  rw [parentCode,rowRuleModel 2 (by decide)]
  change Aperture.PRA.eval (rule 2) (rowVec 2 [p,q])=_
  refine Eq.trans (leafModel 2 [p,q] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp [rowFld,Equations.nz, h0,h1]
  · simp

theorem k2Row (p q r : M) (h0: at1 formValidPR p=S Z) (h1: at1 formValidPR q=S Z) (h2: at1 formValidPR r=S Z) :
    at1 rows (parentCode 3 [p,q,r])=pairN (S Z) (impN (impN (G p) (impN (G q) (G r))) (impN (impN (G p) (G q)) (impN (G p) (G r)))) := by
  rw [parentCode,rowRuleModel 3 (by decide)]
  change Aperture.PRA.eval (rule 3) (rowVec 3 [p,q,r])=_
  refine Eq.trans (leafModel 3 [p,q,r] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> simp [rowFld,Equations.nz, h0,h1,h2]
  · simp

theorem k3Row (p q : M) (h0: at1 formValidPR p=S Z) (h1: at1 formValidPR q=S Z) :
    at1 rows (parentCode 4 [p,q])=pairN (S Z) (impN (impN (negN (G q)) (negN (G p))) (impN (G p) (G q))) := by
  rw [parentCode,rowRuleModel 4 (by decide)]
  change Aperture.PRA.eval (rule 4) (rowVec 4 [p,q])=_
  refine Eq.trans (leafModel 4 [p,q] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp [rowFld,Equations.nz, h0,h1]
  · simp

theorem allDistRow (x p q : M) (h0: at1 formValidPR p=S Z) (h1: at1 formValidPR q=S Z) :
    at1 rows (parentCode 5 [x,p,q])=pairN (S Z) (impN (allN x (impN (G p) (G q))) (impN (allN x (G p)) (allN x (G q)))) := by
  rw [parentCode,rowRuleModel 5 (by decide)]
  change Aperture.PRA.eval (rule 5) (rowVec 5 [x,p,q])=_
  refine Eq.trans (leafModel 5 [x,p,q] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp [rowFld,Equations.nz, h0,h1]
  · simp

theorem allVacuousRow (x p : M) (h0: at1 formValidPR p=S Z) (h1: at2 freePR (G p) x=Z) :
    at1 rows (parentCode 6 [x,p])=pairN (S Z) (impN (G p) (allN x (G p))) := by
  rw [parentCode,rowRuleModel 6 (by decide)]
  change Aperture.PRA.eval (rule 6) (rowVec 6 [x,p])=_
  refine Eq.trans (leafModel 6 [x,p] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp [rowFld,Equations.nz, h0,h1]
  · simp

theorem allElimRow (x t p : M) (h0: at1 termValidPR t=S Z) (h1: at1 formValidPR p=S Z) (h2: at2 safePR (G p) (pairN x (G t))≠Z) :
    at1 rows (parentCode 7 [x,t,p])=pairN (S Z) (impN (allN x (G p)) (substN (G p) x (G t))) := by
  rw [parentCode,rowRuleModel 7 (by decide)]
  change Aperture.PRA.eval (rule 7) (rowVec 7 [x,t,p])=_
  refine Eq.trans (leafModel 7 [x,t,p] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> simp [rowFld,Equations.nz, h0,h1,h2]
  · simp

theorem eqReflRow (t : M) (h0: at1 termValidPR t=S Z) :
    at1 rows (parentCode 8 [t])=pairN (S Z) (eqN (G t) (G t)) := by
  rw [parentCode,rowRuleModel 8 (by decide)]
  change Aperture.PRA.eval (rule 8) (rowVec 8 [t])=_
  refine Eq.trans (leafModel 8 [t] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl <;> simp [rowFld,Equations.nz, h0]
  · simp

theorem eqSubstRow (x t u p : M) (h0: at1 termValidPR t=S Z) (h1: at1 termValidPR u=S Z) (h2: at1 formValidPR p=S Z) (h3: at2 safePR (G p) (pairN x (G t))≠Z) (h4: at2 safePR (G p) (pairN x (G u))≠Z) :
    at1 rows (parentCode 9 [x,t,u,p])=pairN (S Z) (impN (eqN (G t) (G u)) (impN (substN (G p) x (G t)) (substN (G p) x (G u)))) := by
  rw [parentCode,rowRuleModel 9 (by decide)]
  change Aperture.PRA.eval (rule 9) (rowVec 9 [x,t,u,p])=_
  refine Eq.trans (leafModel 9 [x,t,u,p] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> simp [rowFld,Equations.nz, h0,h1,h2,h3,h4]
  · simp

theorem pa1Row (t : M) (h0: at1 termValidPR t=S Z) :
    at1 rows (parentCode 10 [t])=pairN (S Z) (negN (eqN (succN (G t)) zeroN)) := by
  rw [parentCode,rowRuleModel 10 (by decide)]
  change Aperture.PRA.eval (rule 10) (rowVec 10 [t])=_
  refine Eq.trans (leafModel 10 [t] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl <;> simp [rowFld,Equations.nz, h0]
  · simp

theorem pa2Row (t u : M) (h0: at1 termValidPR t=S Z) (h1: at1 termValidPR u=S Z) :
    at1 rows (parentCode 11 [t,u])=pairN (S Z) (impN (eqN (succN (G t)) (succN (G u))) (eqN (G t) (G u))) := by
  rw [parentCode,rowRuleModel 11 (by decide)]
  change Aperture.PRA.eval (rule 11) (rowVec 11 [t,u])=_
  refine Eq.trans (leafModel 11 [t,u] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp [rowFld,Equations.nz, h0,h1]
  · simp

theorem pa3Row (t : M) (h0: at1 termValidPR t=S Z) :
    at1 rows (parentCode 12 [t])=pairN (S Z) (eqN (addN (G t) zeroN) (G t)) := by
  rw [parentCode,rowRuleModel 12 (by decide)]
  change Aperture.PRA.eval (rule 12) (rowVec 12 [t])=_
  refine Eq.trans (leafModel 12 [t] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl <;> simp [rowFld,Equations.nz, h0]
  · simp

theorem pa4Row (t u : M) (h0: at1 termValidPR t=S Z) (h1: at1 termValidPR u=S Z) :
    at1 rows (parentCode 13 [t,u])=pairN (S Z) (eqN (addN (G t) (succN (G u))) (succN (addN (G t) (G u)))) := by
  rw [parentCode,rowRuleModel 13 (by decide)]
  change Aperture.PRA.eval (rule 13) (rowVec 13 [t,u])=_
  refine Eq.trans (leafModel 13 [t,u] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp [rowFld,Equations.nz, h0,h1]
  · simp

theorem pa5Row (t : M) (h0: at1 termValidPR t=S Z) :
    at1 rows (parentCode 14 [t])=pairN (S Z) (eqN (mulN (G t) zeroN) zeroN) := by
  rw [parentCode,rowRuleModel 14 (by decide)]
  change Aperture.PRA.eval (rule 14) (rowVec 14 [t])=_
  refine Eq.trans (leafModel 14 [t] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl <;> simp [rowFld,Equations.nz, h0]
  · simp

theorem pa6Row (t u : M) (h0: at1 termValidPR t=S Z) (h1: at1 termValidPR u=S Z) :
    at1 rows (parentCode 15 [t,u])=pairN (S Z) (eqN (mulN (G t) (succN (G u))) (addN (mulN (G t) (G u)) (G t))) := by
  rw [parentCode,rowRuleModel 15 (by decide)]
  change Aperture.PRA.eval (rule 15) (rowVec 15 [t,u])=_
  refine Eq.trans (leafModel 15 [t,u] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp [rowFld,Equations.nz, h0,h1]
  · simp

theorem ltZeroRow (t : M) (h0: at1 termValidPR t=S Z) :
    at1 rows (parentCode 16 [t])=pairN (S Z) (negN (ltN (G t) zeroN)) := by
  rw [parentCode,rowRuleModel 16 (by decide)]
  change Aperture.PRA.eval (rule 16) (rowVec 16 [t])=_
  refine Eq.trans (leafModel 16 [t] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl <;> simp [rowFld,Equations.nz, h0]
  · simp

theorem ltSuccRow (t u : M) (h0: at1 termValidPR t=S Z) (h1: at1 termValidPR u=S Z) :
    at1 rows (parentCode 17 [t,u])=pairN (S Z) (iffN (ltN (G t) (succN (G u))) (orN (ltN (G t) (G u)) (eqN (G t) (G u)))) := by
  rw [parentCode,rowRuleModel 17 (by decide)]
  change Aperture.PRA.eval (rule 17) (rowVec 17 [t,u])=_
  refine Eq.trans (leafModel 17 [t,u] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> simp [rowFld,Equations.nz, h0,h1]
  · simp

theorem indRow (x p : M) (h0: at1 formValidPR p=S Z) (h1: at2 safePR (G p) (pairN x zeroN)≠Z) (h2: at2 safePR (G p) (pairN x (succN (varN x)))≠Z) :
    at1 rows (parentCode 18 [x,p])=pairN (S Z) (impN (substN (G p) x zeroN) (impN (allN x (impN (G p) (substN (G p) x (succN (varN x))))) (allN x (G p)))) := by
  rw [parentCode,rowRuleModel 18 (by decide)]
  change Aperture.PRA.eval (rule 18) (rowVec 18 [x,p])=_
  refine Eq.trans (leafModel 18 [x,p] _ _ ?_) ?_
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> simp [rowFld,Equations.nz, h0,h1,h2]
  · simp

#print axioms k1Row
#print axioms indRow
end PALogic.Spec.PA.Certificate.NumericalCheck.Model
