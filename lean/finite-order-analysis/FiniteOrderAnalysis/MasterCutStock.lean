import FiniteOrderAnalysis.MasterGradePositions
import FiniteOrderAnalysis.HenkinPRPullback

/-! Exact original numerical master width cuts and literal same-theory proofs. -/
set_option autoImplicit false

namespace FiniteOrderAnalysis.MasterGradePositions
open Aperture Aperture.Bridge Aperture.Batch Aperture.Code
open FiniteOrderAnalysis.HenkinOrderClosure
open Z3Source Aperture.Formula
open scoped Classical

def widthCode : PR 1 := one first (one pred second)
def wordCode : PR 1 := one second (one pred second)

theorem widthCodeExact (x : Nat) : unary widthCode x = widthOf x := by
  unfold widthCode unary
  rw [runOne,runFirst,runOne,runPred]
  change (decode (unary second x - 1)).1 = widthOf x
  rw [runSecond]

theorem wordCodeExact (x : Nat) : unary wordCode x = wordOf x := by
  unfold wordCode unary
  rw [runOne,runSecond,runOne,runPred]
  change (decode (unary second x - 1)).2 = wordOf x
  rw [runSecond]

def withinPR (g d : Nat) : PR 1 :=
  chooseZero Graded.Wide.literalValid (constant 1)
    (ltIf first (constant g) (constant 1)
      (eqIf first (constant g)
        (chooseZero second .zero (ltIf widthCode (constant (d+1)) (constant 1) .zero))
        .zero))

theorem withinPRExact (g d x : Nat) : unary (withinPR g d) x = if Within g d x then 1 else 0 := by
  unfold unary withinPR
  rw [runChoose,runLt,runEq,runChoose,runLt]
  simp only [runConstant]
  change (if unary Graded.Wide.literalValid x = 0 then 1 else
    if unary first x < g then 1 else if unary first x = g then
      if unary second x = 0 then 0 else if unary widthCode x < d+1 then 1 else 0 else 0) = _
  rw [runFirst,runSecond,widthCodeExact,Graded.Wide.literalValidEq]
  change (if (if isValid x then 1 else 0) = 0 then 1 else
    if gradeOf x < g then 1 else if gradeOf x = g then
      if tailOf x = 0 then 0 else if widthOf x < d+1 then 1 else 0 else 0) = _
  by_cases e:isValid x=true
  · simp [Within,e]
    by_cases h:gradeOf x<g
    · simp [h]
    · by_cases j:gradeOf x=g
      · by_cases k:tailOf x=0 <;> simp [j,k,Nat.lt_succ_iff]
      · simp [h,j]
  · have f:isValid x=false:=Bool.eq_false_iff.mpr e
    simp [Within,f]

def mapNamePR (g : Nat) : PR 1 :=
  chooseZero Graded.Wide.literalValid (pair .zero (.proj 0))
    (ltIf first (constant g) (pair (inc first) second)
      (pair (add (constant (g+1)) widthCode) wordCode))

theorem mapNamePRExact (g x : Nat) : unary (mapNamePR g) x = mapName g x := by
  unfold unary mapNamePR
  rw [runChoose,runLt,runPair,runPair,runPair,runInc,runAdd]
  simp only [runConstant]
  change (if unary Graded.Wide.literalValid x=0 then encode 0 x else
    if unary first x < g then encode (unary first x+1) (unary second x)
      else encode (g+1+unary widthCode x) (unary wordCode x)) = _
  rw [runFirst,runSecond,widthCodeExact,wordCodeExact,Graded.Wide.literalValidEq]
  change (if (if isValid x then 1 else 0)=0 then encode 0 x else
    if gradeOf x < g then encode (gradeOf x+1) (tailOf x)
      else encode (g+1+widthOf x) (wordOf x)) = _
  by_cases h:isValid x=true
  · simp [mapName,h]
  · have f:isValid x=false:=Bool.eq_false_iff.mpr h
    simp [mapName,f]

theorem mapExact {g d x y : Nat} (hx : Within g d x) (hy : Within g d y) :
    test (finite g d).code (mapName g y) (mapName g x)=1 ↔ master.lt y x := by
  constructor
  · intro h
    rcases master.total y x with rfl|h'|h'
    · exact False.elim ((finite g d).irreflexive _ h)
    · exact h'
    · exact False.elim ((finite g d).irreflexive _ ((finite g d).transitive h (mapMono hy h')))
  · exact mapMono hx

def finiteCode (g d : Nat) : PR 2 :=
  taggedSum first second (paddedCut (Graded.Code.program 0 0) .zero)
    (((List.finRange g).map fun h=>(h.val+1,Graded.Wide.program h.val)) ++
      ((List.finRange (d+1)).map fun e=>(g+1+e.val,Graded.Code.program g e.val)))

theorem finiteCodeExact (g d : Nat) : finiteCode g d = (finite g d).code := by
  unfold finiteCode finite FiniteOrderAnalysis.TaggedPresentations.taggedPresent
    FiniteOrderAnalysis.TaggedPresentations.code rows FiniteOrderAnalysis.TaggedPresentations.entries
  simp only [List.map_append,List.map_map]
  rfl

def literalCut (g d : Nat) : PR 2 :=
  paddedCut (imageRel (finiteCode g d) (mapNamePR g)) (withinPR g d)

theorem literalCutExact (g d y x : Nat) : test (literalCut g d) y x =
    if Within g d y then
      if Within g d x then (if master.lt y x then 1 else 0) else 0
    else if Within g d x then 1 else if y<x then 1 else 0 := by
  unfold literalCut
  rw [finiteCodeExact,paddedCutExact,withinPRExact,withinPRExact,imageRelExact,mapNamePRExact,mapNamePRExact]
  by_cases hy:Within g d y <;> by_cases hx:Within g d x <;> simp [hy,hx]
  rcases (finite g d).binary (mapName g y) (mapName g x) with hz|ho
  · rw [hz,ite_eq_right]
    intro e
    have := (mapExact hx hy).mpr e
    omega
  · rw [ho,ite_eq_left ((mapExact hx hy).mp ho)]

theorem literalCutStock (g d : Nat) :
    ∃ p : Pf,infer (Ctx.empty (g+2)) p=some ⟨[],[WO (formula (literalCut g d))]⟩ := by
  unfold literalCut
  rw [finiteCodeExact]
  exact cutStock (by omega) _ _ (imageStock (by omega) _ _ ⟨(finite g d).proof,(finite g d).checked⟩)

#print axioms withinPRExact
#print axioms mapNamePRExact
#print axioms literalCut
#print axioms literalCutExact
#print axioms literalCutStock
end FiniteOrderAnalysis.MasterGradePositions
