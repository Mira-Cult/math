import OriginalSeedRecoder.Transport.ReviewSchemaValid

/-! Each of the six stock PA axiom formulas is well formed in any
    accepted context containing the number sort. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (ltLit)
open Z3Source (PAAxiom Fm SortTy)

theorem allNumbers (c x : M) : wfM c (pairN (lit 7) (pairN Z x)) ≠ Z ↔
    Z <ₚ F c ∧ wfM (pushM c Z) x ≠ Z := wfQuant (leR _) _ _ _

theorem implyNumbers (c x y : M) : wfM c (pairN (lit 4) (pairN x y)) ≠ Z ↔
    wfM c x ≠ Z ∧ wfM c y ≠ Z :=
  wfBinary (ltLit (show 3 < 4 by decide)) (ltLit (show 4 < 7 by decide)) _ _ _

theorem eqNumbers (c x y : M) :
    wfM c (pairN (lit 1) (pairN Z (pairN (pairN Z x) (pairN Z y)))) ≠ Z ↔
    Z <ₚ F c ∧ nWf c x ≠ Z ∧ nWf c y ≠ Z := by
  change wfM c (bin 1 _ _) ≠ _ ↔ _
  rw [wfEq,hasNum,hasNum];simp only [and_true,and_assoc]

theorem zeroNumber (c : M) : nWf c (pairN (lit 1) Z) ≠ Z ↔ Z <ₚ F c := wfZero ..
theorem addNumbers (c x y : M) : nWf c (pairN (lit 3) (pairN x y)) ≠ Z ↔
    nWf c x ≠ Z ∧ nWf c y ≠ Z := wfOp (ltLit (show 2 < 3 by decide)) c x y
theorem mulNumbers (c x y : M) : nWf c (pairN (lit 4) (pairN x y)) ≠ Z ↔
    nWf c x ≠ Z ∧ nWf c y ≠ Z := wfOp (ltLit (show 2 < 4 by decide)) c x y

theorem pp0 (x : M) : Z <ₚ S x := leSucc (leZ _)
theorem pp1 (x : M) : lit 1 <ₚ S (S x) := leSucc (leSucc (leZ _))

theorem formPA {c : M} (h : ContextOK c) (g : Z <ₚ F c) (a : PAAxiom) :
    wfM c (lit (form a.formula)) ≠ Z := by
  have g' : Z <ₚ F (pushM c Z) := by rw [ctxWidth];exact g
  have e := depthHit (ctxOK h Z) g'
  have f := depthHit h g
  cases a <;> simp only [PAAxiom.formula,Fm.eqN,form,term,num,SortTy.level,litPair,
    show (lit 0:M) = Z from rfl,allNumbers,implyNumbers,eqNumbers,wfNeg,wfVar,wfSucc,
    zeroNumber,addNumbers,mulNumbers,ctxWidth,g,e,f,pp0,pp1,and_self]

theorem choiceWf {c d : M} (hc : ContextOK c) (g : Z <ₚ F c) (a : dataN 29 d = d) :
    wfM c (choiceA d) ≠ Z := by
  obtain ⟨i,_,_,r⟩ := choices d a
  rw [r];exact formPA hc g _

#print axioms formPA
#print axioms choiceWf
end Aperture.PRA.Finite.Checker
