import OriginalSeedRecoder.Transport.ReviewChange
import OriginalSeedRecoder.Transport.ReviewFocus
import OriginalSeedRecoder.Transport.ReviewStructural
import OriginalSeedRecoder.Transport.ReviewLogical
import OriginalSeedRecoder.Transport.ReviewQuant
import OriginalSeedRecoder.Transport.ReviewSchemas
import OriginalSeedRecoder.Transport.ReviewLists
import PrimitiveDescent.Internal.PRDescentReviewContradiction

/-! Two constant arithmetic adapters in every model, not just the standard
    natural numbers.  Neither the grade nor the ambient context is bounded. -/
namespace Aperture.PRA.Finite.Checker.Adapter
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open Printer DescentReview
open Exec (eqvHit eqvMiss ltLit)
variable {M : Type} [Ops M] [Model M]

private def numT (x : M) := pairN Z x
private def n0 : M := pairN O Z
private def n1 (x : M) := pairN (lit 2) x
private def x0 : M := pairN Z Z
private def eqT (x y : M) := equality Z (numT x) (numT y)
private def bad (x : M) := pairN (lit 3) (eqT (n1 x) n0)

private theorem rawZO : lit (Walk.form zo) = eqT (M := M) n0 (n1 n0) := by
  simp only [zo, Z3Source.Fm.eqN, Walk.form, Walk.term, Walk.num, litPair]; rfl
private theorem rawOZ : lit (Walk.form oz) = eqT (M := M) (n1 n0) n0 := by
  simp only [oz, Z3Source.Fm.eqN, Walk.form, Walk.term, Walk.num, litPair]; rfl
private theorem litNode (k d p q : Nat) :
    lit (Walk.node k d p q) = nodeN (lit k) (lit d) (lit p) (lit q : M) := by
  rw [Walk.node, litPair, litPair, litPair]; rfl

private theorem wf0 {c : M} (h : Z <ₚ F c) : hasM c Z (numT n0) ≠ Z := by
  rw [numT, hasNum, n0, wfZero]; exact ⟨h,rfl⟩
private theorem wf1 {c : M} (h : Z <ₚ F c) : hasM c Z (numT (n1 n0)) ≠ Z := by
  rw [numT, hasNum, n1, wfSucc, n0, wfZero]; exact ⟨h,rfl⟩
private theorem wfE {c x y : M} (h : Z <ₚ F c)
    (u : hasM c Z (numT x) ≠ Z) (v : hasM c Z (numT y) ≠ Z) :
    wfM c (eqT x y) ≠ Z :=
  (wfEq ..).mpr ⟨⟨h,u⟩,v⟩
private theorem numSort (g : M) : Z <ₚ F (initEnv (S (S g))) := by
  rw [initWidth]; exact leSucc (leZ _)
theorem zoWf (g : M) : wfM (initEnv (S (S g))) (lit (Walk.form zo)) ≠ Z := by
  rw [rawZO]; exact wfE (numSort g) (wf0 (numSort g)) (wf1 (numSort g))
theorem ozWf (g : M) : wfM (initEnv (S (S g))) (lit (Walk.form oz)) ≠ Z := by
  rw [rawOZ]; exact wfE (numSort g) (wf1 (numSort g)) (wf0 (numSort g))

private theorem bodyWf {c : M} (ok : ContextOK c) (h : Z <ₚ F c) :
    wfM (pushM c Z) (eqT x0 n0) ≠ Z ∧ wfM (pushM c Z) (bad x0) ≠ Z := by
  have h' : Z <ₚ F (pushM c Z) := by rw [ctxWidth]; exact h
  have u : nWf (pushM c Z) x0 ≠ Z := by
    rw [x0,wfVar,depthHit ok h]; exact ⟨h',leSucc (leZ _)⟩
  constructor
  · exact wfE h' ((hasNum ..).mpr ⟨u,rfl⟩) (wf0 h')
  · rw [bad,wfNeg]
    refine wfE h' ((hasNum ..).mpr ⟨?_,rfl⟩) (wf0 h')
    rw [n1,wfSucc]; exact u

private theorem subAtom0 (x : M) :
    substM Z Z (numT x) (eqT x0 n0) = eqT x n0 := by
  unfold eqT equality bin numT x0 n0
  rw [subAtomM (ltLit (show 1 < 3 by decide)) (Equations.nz _)]
  simp only [termSub, fstPair, sndPair, condZ, subVar, eqvHit _ _ rfl, subZeroN]

private theorem subBad (x : M) :
    substM Z Z (numT x) (bad x0) = bad x := by
  unfold bad eqT equality bin numT x0 n0 n1
  rw [subNegM,subAtomM (ltLit (show 1 < 3 by decide)) (Equations.nz _)]
  simp only [termSub, fstPair, sndPair, condZ, subSucc, subVar, eqvHit _ _ rfl, subZeroN]

private theorem menu0 : choiceA (Z : M) = bin 7 Z (bad x0) := by
  unfold choiceA Q.paFm
  rw [menuAt _ _ _ (show at1 Walk.arg (Z:M) = lit 0 by rw [at1,argN];rfl)
    (show 0 ≤ 5 by decide)]
  change eval _ _ = _
  rw [fLitE]
  change lit (Walk.form Z3Source.PAAxiom.succNeZero.formula) = _
  simp only [Z3Source.PAAxiom.formula,Z3Source.Fm.eqN,Walk.form,Walk.term,Walk.num,litPair]
  rfl

private theorem full (x r : M) : consN x r ≠ Z := Equations.nz _
private theorem addLeft {c x l r p : M} (wf : wfM c x ≠ Z)
    (ip : infer c p = S (pairN l r)) :
    infer c (nodeN (lit 3) x p Z) = S (pairN (consN x l) r) := by
  apply (rule3 ..).mpr
  simp only [ip, L, R, predS, fstPair, sndPair]
  exact ⟨wf, Equations.nz _, True.intro⟩
private theorem addRight {c x l r p : M} (wf : wfM c x ≠ Z)
    (ip : infer c p = S (pairN l r)) :
    infer c (nodeN (lit 4) x p Z) = S (pairN l (consN x r)) := by
  apply (rule4 ..).mpr
  simp only [ip, L, R, predS, fstPair, sndPair]
  exact ⟨wf, Equations.nz _, True.intro⟩

private theorem ins1 (x y : M) : insertM O x (consN y Z) = consN y (consN x Z) := by
  change updateM (S x) (S Z) (consN y Z) = _
  rw [updateS, updateZ, base, condS, predS]

private theorem rotL {c x y r p : M}
    (ip : infer c p = S (pairN (consN x (consN y Z)) r)) :
    infer c (nodeN (lit 7) O p Z) = S (pairN (consN y (consN x Z)) r) := by
  apply (rule7 ..).mpr
  simp only [ip, L, R, predS, fstPair, sndPair, headCons, tailCons, countCons, countNil, ins1]
  exact ⟨Equations.nz _, full _ _, leR _, True.intro⟩

private theorem rotR {c x y l p : M}
    (ip : infer c p = S (pairN l (consN x (consN y Z)))) :
    infer c (nodeN (lit 8) O p Z) = S (pairN l (consN y (consN x Z))) := by
  apply (rule8 ..).mpr
  simp only [ip, L, R, predS, fstPair, sndPair, headCons, tailCons, countCons, countNil, ins1]
  exact ⟨Equations.nz _, full _ _, leR _, True.intro⟩

private theorem cutT {c x l r p q : M} (wf : wfM c x ≠ Z)
    (ip : infer c p = S (pairN l (consN x r)))
    (iq : infer c q = S (pairN (consN x l) r)) :
    infer c (nodeN (lit 9) x p q) = S (pairN l r) := by
  apply (rule9 ..).mpr
  simp only [ip, iq, L, R, predS, fstPair, sndPair, headCons, tailCons]
  exact ⟨wf, Equations.nz _, Equations.nz _, full _ _, full _ _, True.intro, True.intro, True.intro, True.intro, True.intro⟩

private theorem sameT {c : M} (h : Z <ₚ F c) :
    infer c (nodeN (lit 27) (pairN Z (numT n0)) Z Z) =
      S (pairN Z (consN (eqT n0 n0) Z)) := by
  apply (rule27 ..).mpr
  simp only [fstPair,sndPair]
  exact ⟨⟨h,wf0 h⟩,rfl⟩

private theorem switchT {c : M} (ok : ContextOK c) (h : Z <ₚ F c) :
    infer c (nodeN (lit 28) (pairN Z (pairN (numT n0)
      (pairN (numT (n1 n0)) (eqT x0 n0)))) Z Z) =
      S (pairN (consN (eqT n0 (n1 n0)) (consN (eqT n0 n0) Z))
        (consN (eqT (n1 n0) n0) Z)) := by
  apply (rule28 ..).mpr
  simp only [fstPair,sndPair,subAtom0]
  exact ⟨⟨⟨⟨h,wf0 h⟩,wf1 h⟩,(bodyWf ok h).1⟩,rfl⟩

theorem turnOK (g : M) :
    infer (initEnv (S (S g))) (lit (Walk.proof turn)) =
      S (pairN (consN (lit (Walk.form zo)) Z) (consN (lit (Walk.form oz)) Z)) := by
  have h := numSort g
  have hi := wfE h (wf0 h) (wf1 h)
  have hj := wfE h (wf1 h) (wf0 h)
  have ii := wfE h (wf0 h) (wf0 h)
  have l := addLeft hi (rotR (addRight hj (sameT h)))
  have r := rotL (switchT (initOK _) h)
  simp only [turn,zo,oz,zz,Z3Source.Fm.eqN,Walk.proof,litNode,Walk.form,Walk.term,Walk.num,litPair]
  exact cutT ii l r

private theorem noT {c : M} (h : Z <ₚ F c) :
    infer c (nodeN (lit 29) Z Z Z) = S (pairN Z (consN (bin 7 Z (bad x0)) Z)) := by
  apply (rule29 ..).mpr
  rw [menu0]
  exact ⟨h,rfl⟩

private theorem opposeT {c : M} (ok : ContextOK c) (h : Z <ₚ F c) :
    infer c (nodeN (lit 20) (pairN Z (pairN (bad x0) (numT n0)))
      (nodeN (lit 10) Z (nodeN (lit 1) (eqT (n1 n0) n0) Z Z) Z) Z) =
      S (pairN (consN (bin 7 Z (bad x0)) (consN (eqT (n1 n0) n0) Z)) Z) := by
  have idT : infer c (nodeN (lit 1) (eqT (n1 n0) n0) Z Z) =
      S (pairN (consN (eqT (n1 n0) n0) Z) (consN (eqT (n1 n0) n0) Z)) :=
    (rule1 ..).mpr ⟨wfE h (wf1 h) (wf0 h), rfl⟩
  have negT : infer c (nodeN (lit 10) Z (nodeN (lit 1) (eqT (n1 n0) n0) Z Z) Z) =
      S (pairN (consN (bad n0) (consN (eqT (n1 n0) n0) Z)) Z) := by
    apply (rule10 ..).mpr
    simp only [idT, L, R, predS, fstPair, sndPair, headCons, tailCons]
    exact ⟨Equations.nz _, full _ _, rfl⟩
  apply (rule20 ..).mpr
  simp only [negT, L, R, predS, fstPair, sndPair, headCons, tailCons,subBad]
  exact ⟨⟨⟨h,(bodyWf ok h).2⟩,wf0 h⟩,Equations.nz _, full _ _, True.intro, True.intro⟩

theorem denyOK (g : M) :
    infer (initEnv (S (S g))) (lit (Walk.proof deny)) =
      S (pairN (consN (lit (Walk.form oz)) Z) Z) := by
  have h := numSort g
  have k := initOK (S (S g))
  have a := (wfQuant (leR (lit 7)) _ _ _).mpr ⟨h,(bodyWf k h).2⟩
  have l := addLeft (wfE h (wf1 h) (wf0 h)) (noT h)
  have r := opposeT k h
  simp only [deny,oz,Z3Source.Fm.eqN,Z3Source.PAAxiom.formula,Walk.proof,Walk.axiomNo,litNode,
    Walk.form,Walk.term,Walk.num,litPair]
  exact cutT a l r

#print axioms zoWf
#print axioms ozWf
#print axioms turnOK
#print axioms denyOK

end Aperture.PRA.Finite.Checker.Adapter
