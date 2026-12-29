import GradedClocks.GraphMarker
import MarkerAddressPRA
import OriginalSeedRecoder.Arithmetic.PRANative

/-! Object-PRA transfer via the exact graph-marker chart. -/
namespace Aperture.MarkerAddress.Graph.Model
open Aperture.PRA Aperture.PRA.Rows Aperture.PRA.Exec Bridge Code
open Aperture.MarkerAddress.Model
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

/-- This is an extensionality theorem for packed rows in arbitrary PRA
models, proved by bounded reverse induction (not standard-list recursion). -/
theorem wordExt (u v : X) (hw : width u = width v)
    (hs : ∀ i, i <ₚ width u → slot i u = slot i v) : u = v := by
  let n := width u
  have aux : ∀ j, j ≤ₚ n → drop (n ⊖ₚ j) u = drop (n ⊖ₚ j) v := by
    refine Aperture.PRA.Model.induction _ (by unfold n; pra_matrix) ?_ ?_
    · intro _
      rw [subZ,show n = width u from rfl,widthEnd,hw,widthEnd]
    · intro j ih hit
      let i := n ⊖ₚ S j
      have hi : i <ₚ n := reflectLt hit
      have ht := hs i hi
      have eq : tail (drop i u) = tail (drop i v) := by
        rw [← dropS,← dropS]
        exact (by simpa [i,ltDiff hit] using ih (leTrans (leStep _) hit))
      have hu : drop i u ≠ Z := bounds.mp hi
      have hv : drop i v ≠ Z := bounds.mp (by unfold inBounds; rw [← hw]; exact hi)
      rcases Specialize.split (drop i u) with e|⟨a,b,e⟩
      · exact False.elim (hu e)
      rcases Specialize.split (drop i v) with f|⟨c,d,f⟩
      · exact False.elim (hv f)
      change head (drop i u) = head (drop i v) at ht
      rw [e,f,headCons,headCons] at ht
      rw [e,f,tailCons,tailCons] at eq
      rw [e,f,ht,eq]
  have e := aux n (leR n)
  rw [subSelf,dropZ,dropZ] at e
  exact e

/-- A tabulated word extends by precisely one known entry. -/
theorem makeSnoc (f : PR 2) (n x : X) :
    at2 (Rows.make f) (S n) x = snoc (at2 (Rows.make f) n x) (at2 f n x) := by
  apply wordExt
  · rw [makeWidth,snocWidth,makeWidth]
  · intro i hi
    rw [makeWidth] at hi
    rw [makeSlot f x hi]
    rcases ltOrEq (lePred hi) with lt|eq
    · rw [snocSlot _ _ (by rw [makeWidth]; exact lt),makeSlot f x lt]
    · subst i
      change at2 f n x = head (drop n (snoc (at2 (Rows.make f) n x) (at2 f n x)))
      have e := snocDrop (at2 (Rows.make f) n x) (at2 f n x)
      rw [makeWidth] at e
      rw [e,headCons]


/-- Literal encoding of one known graph digit as an accepted fair receipt. -/
theorem digitModel (a : X) : at1 digitPR a = pairN (pairN a a) Z := by
  unfold at1 digitPR
  simp only [pra_eval,Equations.proj]

theorem snocModel (w a : X) : at2 snocPR w a = snoc w a := by
  unfold at2 snocPR snoc revOnto consN
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero]
  rfl

theorem macroAt (w a : X)
    (h : at1 Graded.Wide.literalValid (P (snoc w a)) ≠ Z) :
    receiptEval interface (S w) (at1 digitPR a) = S (snoc w a) := by
  rw [digitModel]
  unfold receiptEval interface
  rw [predS,fstPair,sndPair]
  unfold at3 acceptedStatusPR
  simp only [chooseE,threeModel,Equations.proj,Equations.zero,PRA.push,Fin.cases_zero]
  have hl : at3 (leastPR { macroCode := graphMacro, schedule := second }) Z w (pairN a a) = O := by
    unfold at3 leastPR
    rw [Equations.recZ,incE,Equations.zero]
    rfl
  change cond (at3 (leastPR interface) Z w (pairN a a)) Z (at3 (statusPR interface) w (pairN a a) Z) = _
  rw [show at3 (leastPR interface) Z w (pairN a a) = O from hl,condNZ (show (O:X) ≠ Z from Equations.nz Z)]
  unfold at3 statusPR
  rw [Equations.comp]
  have ee : (fun j : Fin 3 => Aperture.PRA.eval (Fin.cases (.proj 0) (fun j => Fin.cases (one interface.schedule (.proj 1)) (fun _ => .proj 2) j) j)
      (Aperture.PRA.push w (Aperture.PRA.push (pairN a a) (Aperture.PRA.push Z Fin.elim0)))) =
      (Aperture.PRA.push w (Aperture.PRA.push (at1 second (pairN a a)) (Aperture.PRA.push Z Fin.elim0))) := by
    funext j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun z => Fin.elim0 z) j) j) j <;> simp only [Fin.cases_zero,Fin.cases_succ,Equations.proj,oneE] <;> rfl
  rw [ee]
  change Aperture.PRA.eval graphMacro (Aperture.PRA.push w (Aperture.PRA.push (at1 second (pairN a a)) (Aperture.PRA.push Z Fin.elim0))) = _
  rw [gE,sndPair]
  unfold graphMacro
  simp only [chooseE,twoE,oneE,Equations.proj,Equations.zero,incE,subE,constModel]
  change cond Z (cond (at1 Graded.Wide.literalValid (at2 snocPR w a ⊖ₚ S Z)) Z (S (at2 snocPR w a))) Z = _
  rw [condZ,snocModel]
  rw [subS,subZ,condNZ h]

/-- Construct a path directly by primitive recursion, not receipt search. -/
def trajectory (digit : PR 2) : PR 2 :=
  .recN .zero (two snocPR (.proj 0) (one digitPR (two digit (.proj 1) (.proj 2))))

theorem trajectoryZ (digit : PR 2) (x : X) : at2 (trajectory digit) Z x = Z := by
  unfold at2 trajectory
  rw [Equations.recZ,Equations.zero]

theorem trajectoryS (digit : PR 2) (x n : X) :
    at2 (trajectory digit) (S n) x = snoc (at2 (trajectory digit) n x) (at1 digitPR (at2 digit n x)) := by
  unfold at2 trajectory
  rw [Equations.recS,twoE,oneE,twoE,Equations.proj,Equations.proj,Equations.proj]
  rw [snocModel]
  rfl

/-- Exact source trace bridge. All premises are literal numerical
identities in a PRA model; no metatheoretic legality or WF is used. -/
theorem trajectoryCheck (word digit : PR 2) (x : X)
    (zero : at2 word Z x = Z)
    (step : ∀ n, at2 word (S n) x = snoc (at2 word n x) (at2 digit n x))
    (legal : ∀ n, at1 Graded.Wide.literalValid (P (at2 word (S n) x)) ≠ Z) :
    ∀ n, ck interface (at2 (trajectory digit) n x) Z = S (at2 word n x) := by
  refine Aperture.PRA.Model.induction _ (by unfold ck; pra_matrix) ?_ ?_
  · rw [trajectoryZ,zero,ckE]
    simp [ckAt,ckRun,runZ,sndPair]
  · intro n ih
    rw [trajectoryS,ckAppend _ _ _ _ (by rw [ih]; exact Equations.nz _),ih,step]
    apply macroAt
    rw [← step]
    exact legal n

/-- Every actual extension strictly descends in the literal intrinsic
comparator. The two-code offset reserves the initial seed classes. -/
def actualMark (digit : PR 2) : PR 2 := add (trajectory digit) (constantPR 2)

theorem markAt (digit : PR 2) (n x : X) :
    at2 (actualMark digit) n x = S (S (at2 (trajectory digit) n x)) := by
  unfold at2 actualMark
  simp only [addE,constModel]
  change at2 (trajectory digit) n x ⊕ₚ S (S Z) = _
  rw [addS,addS,addZ]
  rfl

theorem trajectoryDescends (word digit : PR 2) (x : X)
    (zero : at2 word Z x = Z)
    (step : ∀ n, at2 word (S n) x = snoc (at2 word n x) (at2 digit n x))
    (legal : ∀ n, at1 Graded.Wide.literalValid (P (at2 word (S n) x)) ≠ Z) (n : X) :
    at2 (beforeCodePR interface 0) (at2 (actualMark digit) (S n) x) (at2 (actualMark digit) n x) = O := by
  have ckEq := trajectoryCheck word digit x zero step legal n
  have e : at2 (actualMark digit) (S n) x = at2 appendOnePR (at2 (actualMark digit) n x) (at1 digitPR (at2 digit n x)) := by
    rw [markAt,markAt,trajectoryS,appendOneE,subSS,subSS,subZ,addS,addS,addZ]
  rw [e]
  apply Aperture.MarkerAddress.Model.localDescentModel
  unfold at2 appendGuardPR
  rw [Exec.lessE]
  simp only [constModel,chooseE,threeModel,oneE,twoE,Equations.proj,Equations.zero,subE,predE,fE,gE,PRA.push,Fin.cases_zero]
  let a := at2 (actualMark digit) n x
  let r := at1 digitPR (at2 digit n x)
  change Exec.less a (S (S Z)) Z (cond (ck interface (a ⊖ₚ S (S Z)) Z) Z
    (cond (receiptEval interface (ck interface (a ⊖ₚ S (S Z)) Z) r) Z O)) = O
  dsimp [a,r]
  rw [markAt]
  have le : S (S (Z:X)) ≤ₚ S (S (at2 (trajectory digit) n x)) := leSucc (leSucc (leZ _))
  rw [Exec.large le,subSS,subSS,subZ]
  change cond (ck interface (at2 (trajectory digit) n x) Z) Z
    (cond (receiptEval interface (ck interface (at2 (trajectory digit) n x) Z) (at1 digitPR (at2 digit n x))) Z O) = O
  rw [ckEq,condNZ (Equations.nz _),macroAt _ _ (by rw [← step]; exact legal n),condNZ (Equations.nz _)]

#print axioms trajectoryDescends
#print axioms wordExt
#print axioms makeSnoc
end Aperture.MarkerAddress.Graph.Model
