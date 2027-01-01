import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeCNFModelTrans
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetListModel
import PRALogic.ModelAutomation.ParametricCourse
import PRALogic.ModelAutomation.WordIndex

/-! Append on the actual packed CNF exponent lists. This is *list*
concatenation, never ordinal addition. The continuation of a valid
prefix is legal when its exponent range lies below that prefix. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace BeeperPA.Ordinal.Coding.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.WordIndex
open Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def appendStep : PR 3 := chooseZero (.proj 1) (.proj 0)
  (inc (pair (hd (.proj 1)) (lookupPrev (.proj 2) (.proj 1) (tl (.proj 1)))))
def appendPR : PR 2 := paramCoursePR appendStep
def appendM (a b : M) := at2 appendPR a b

theorem appendZero (b : M) : appendM Z b=b := by
  unfold appendM appendPR
  rw [paramCourseExact]
  unfold at3 appendStep
  rw [chooseE,Equations.proj,Equations.proj]
  change cond Z b _ = b
  rw [condZ]

theorem appendCons (e a b : M) : appendM (consN e a) b=consN e (appendM a b) := by
  unfold appendM appendPR
  rw [paramCourseExact]
  let v := push b (push (consN e a) (push (at2 (paramTablePR appendStep) (consN e a) b) Fin.elim0))
  have v1 : v 1=consN e a := rfl
  have v2 : v 2=at2 (paramTablePR appendStep) (consN e a) b := rfl
  change Aperture.PRA.eval appendStep v=consN e (at2 (paramCoursePR appendStep) a b)
  unfold appendStep
  have hn : consN e a≠Z := Equations.nz _
  rw [chooseE,Equations.proj,v1,condNZ hn,incE,pairE,headE,Equations.proj,v1,headCons]
  rw [paramLookup (.proj 2) (.proj 1) (tl (.proj 1)) v appendStep b]
  · rw [tailE,Equations.proj,v1,tailCons];rfl
  · rw [Equations.proj,Equations.proj,v1,v2]
  · rw [tailE,Equations.proj,v1,tailCons];exact consGrows e a

theorem appendRightZero (a : M) : appendM a Z=a := by
  -- Quantifier-free induction on the *actual* raw code, using its cons children.
  let p : PR 1 := eqIf (two appendPR (.proj 0) .zero) (.proj 0) (constant 1) .zero
  have e (a : M) : at1 p a=O ↔ appendM a Z=a := by
    unfold p at1
    simp only [eqIfE',twoE,Equations.proj,Equations.zero,constE]
    change (if appendM a Z=a then O else Z)=O ↔ _
    split <;> simp_all [show (Z:M)≠O from fun h=>Equations.nz _ h.symm]
  apply (e a).mp
  apply strongBool1
  intro a ih
  apply (e a).mpr
  rcases splitWord a with h|⟨x,r,h⟩
  · rw [h,appendZero]
  · rw [h,appendCons,(e r).mp (ih r (h ▸ consGrows x r))]

/-- Raw lexicographic boundary lemma for the unchanged comparator. If a
word y is not below the prefix p and is strictly below p followed by e,
then it has exactly that prefix and its remainder is below the one-term
word [e]. The exposed remainder is the literal PR drop by prefix length. -/
def boundaryTest : PR 1 :=
  let p := one first (.proj 0)
  let y := one first (one second (.proj 0))
  let e := one second (one second (.proj 0))
  let oneEword := inc (pair e .zero)
  let r := two (iterate tails) (one wordLengthPR p) y
  let t : PR 1 := constant 1
  eqIf (two rawLess y p) t t
    (eqIf (two rawLess y (two appendPR p oneEword)) t
      (eqIf (two appendPR p r) y (two rawLess r oneEword) .zero) t)

theorem boundaryIff (p y e : M) : at1 boundaryTest (pairN p (pairN y e))=O ↔
    (lessM y p≠O → lessM y (appendM p (consN e Z))=O →
      appendM p (drop (at1 wordLengthPR p) y)=y ∧ lessM (drop (at1 wordLengthPR p) y) (consN e Z)=O) := by
  unfold at1 boundaryTest
  simp only [eqIfE',oneE,twoE,Equations.proj,constE,Equations.zero,incE,pairE,iterE]
  change (if lessM (F (G (pairN p (pairN y e)))) (F (pairN p (pairN y e)))=O then O else
    if lessM (F (G (pairN p (pairN y e)))) (appendM (F (pairN p (pairN y e))) (consN (G (G (pairN p (pairN y e)))) Z))=O then
      if appendM (F (pairN p (pairN y e))) (drop (at1 wordLengthPR (F (pairN p (pairN y e)))) (F (G (pairN p (pairN y e)))))=F (G (pairN p (pairN y e))) then
        lessM (drop (at1 wordLengthPR (F (pairN p (pairN y e)))) (F (G (pairN p (pairN y e))))) (consN (G (G (pairN p (pairN y e)))) Z) else Z
      else O)=O ↔ (lessM y p≠O → lessM y (appendM p (consN e Z))=O → appendM p (drop (at1 wordLengthPR p) y)=y ∧ lessM (drop (at1 wordLengthPR p) y) (consN e Z)=O)
  simp only [fstPair,sndPair]
  by_cases a : lessM y p=O <;> by_cases b : lessM y (appendM p (consN e Z))=O <;>
    by_cases c : appendM p (drop (at1 wordLengthPR p) y)=y <;> simp [a,b,c,show (Z:M)≠O from fun h=>Equations.nz _ h.symm]

theorem prefixBoundary (p y e : M) (h0 : lessM y p≠O) (h1 : lessM y (appendM p (consN e Z))=O) :
    appendM p (drop (at1 wordLengthPR p) y)=y ∧ lessM (drop (at1 wordLengthPR p) y) (consN e Z)=O := by
  have all : ∀ q : M, at1 boundaryTest q=O := by
    apply strongBool1
    intro q ih
    let p:=F q;let y:=F (G q);let e:=G (G q)
    have eq : pairN p (pairN y e)=q := by dsimp [p,y,e];rw [decodePair,decodePair]
    rw [←eq]
    apply (boundaryIff p y e).mpr
    intro h0 h1
    rcases splitWord p with pz|⟨a,r,pc⟩
    · rw [pz,appendZero] at h1
      rw [pz,appendZero,lengthZero,dropZ]
      exact ⟨rfl,h1⟩
    · have pn : p≠Z := by rw [pc];exact Equations.nz _
      have yn : y≠Z := by intro yz;exact h0 (yz.symm ▸ lessZeroLeft p pn)
      rcases splitWord y with yz|⟨b,s,yc⟩
      · contradiction
      · have heads : b=a := by
          by_cases ne : b=a
          · exact ne
          · rw [pc,yc,lessCons,ite_eq_right ne] at h0
            rw [pc,yc,appendCons,lessCons,ite_eq_right ne] at h1
            exact False.elim (h0 h1)
        have h0' : lessM s r≠O := by rw [pc,yc,lessCons,ite_eq_left heads] at h0;exact h0
        have h1' : lessM s (appendM r (consN e Z))=O := by rw [pc,yc,appendCons,lessCons,ite_eq_left heads] at h1;exact h1
        have pr : r<ₚp := by rw [pc];exact consGrows a r
        have ys : s<ₚy := by rw [yc];exact consGrows b s
        have sm : pairN r (pairN s e)<ₚq := eq ▸ pairStrictBoth r _ p _ pr (OrdinalProperties.Goodstein.Model.pairStrictLeft s y e ys)
        have h := (boundaryIff r s e).mp (ih _ sm) h0' h1'
        rw [pc,yc,lengthCons,dropCons,appendCons,h.1,heads]
        exact ⟨rfl,h.2⟩
  exact (boundaryIff _ _ _).mp (all _) h0 h1

#print axioms appendRightZero
#print axioms prefixBoundary
end BeeperPA.Ordinal.Coding.Model
