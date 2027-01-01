import GradedClocks.ClosedOpening.Numerical.FoldVerify
import GradedClockArithmetic.ClosedOpening.ModelBuild
import PRALogic.ModelAutomation.PackedCourse

/-! Exact local checker equations in arbitrary PRA models. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.FoldModel
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

def row (a : Form) (r x : M) : M := pairN r (pairN (lit (formEncode a)) x)
def verify (n d : Nat) (t : M) := at1 (Fold.verifyPR n d) t
def certified (n d : Nat) (p t : M) := at2 (Fold.certificatePR n d) p t = O
def verifyStep (n d : Nat) : PR 2 :=
  let i : PR 2 := .proj 0
  chooseZero i (constant 1) (eqIf (two (Fold.rulePR n d) (hd i) (tl i)) (constant 1)
    (FiniteTrace.PRCourse.prev (tl i)) .zero)

omit [Model M] in
theorem verifyEq (n d : Nat) (t : M) :
    verify n d t = FiniteTrace.PRCourse.courseM (verifyStep n d) t := rfl

theorem verifyZero (n d : Nat) : verify n d (Z:M) = O := by
  rw [verifyEq,FiniteTrace.PRCourse.courseEqM]
  unfold at2 verifyStep
  rw [chooseE,Equations.proj,constE]
  change cond Z _ _ = O
  rw [condZ]
  rfl

theorem verifyCons (n d : Nat) (p t : M) :
    verify n d (consN p t) =
      eqv (at2 (Fold.rulePR n d) p t) O (verify n d t) Z := by
  rw [verifyEq,FiniteTrace.PRCourse.courseEqM]
  let v := consN p t
  let s := FiniteTrace.PRCourse.tableM (verifyStep n d) v
  have htail : at2 (tl (.proj 0) : PR 2) v s = t := by
    unfold at2
    rw [tailE,Equations.proj]
    change tail (consN p t) = t
    exact tailCons _ _
  have prev := FiniteTrace.PRCourse.prevCorrectM (verifyStep n d)
    (tl (.proj 0)) v (by rw [htail]; exact consGrows _ _)
  change at2 (verifyStep n d) v s = _
  unfold at2 verifyStep
  rw [chooseE,Equations.proj]
  simp only [Aperture.PRA.push,Fin.cases_zero]
  rw [condNZ (show v ≠ Z from Equations.nz _),eqvE,twoE,
    constE,Equations.zero,headE,tailE,Equations.proj]
  simp only [Aperture.PRA.push,Fin.cases_zero,v,headCons,tailCons]
  change eqv (at2 (Fold.rulePR n d) p t) O
    (at2 (FiniteTrace.PRCourse.prev (tl (.proj 0))) v s) Z = _
  change at2 _ v s = _ at htail
  rw [prev,htail,← verifyEq]
  rfl

theorem certificateEval (n d : Nat) (p t : M) :
    at2 (Fold.certificatePR n d) p t =
      cond t Z (eqv (head t) p (verify n d t) Z) := by
  unfold at2 Fold.certificatePR verify
  rw [chooseE,eqvE,headE,oneE]
  simp only [Equations.proj,Equations.zero,Aperture.PRA.push,Fin.cases_zero]
  rfl

theorem certificateCons (n d : Nat) (p t : M) :
    certified n d p (consN p t) ↔
      at2 (Fold.rulePR n d) p t = O ∧ verify n d t = O := by
  unfold certified
  rw [certificateEval,condNZ (show consN _ _ ≠ Z from Equations.nz _),headCons,eqvHit _ _ rfl,verifyCons]
  by_cases e : at2 (Fold.rulePR n d) p t = O
  · rw [eqvHit _ _ e]
    simp [e]
  · rw [eqvMiss _ _ e]
    simp only [e,false_and]
    exact iff_of_false (fun h => Equations.nz _ h.symm) (fun h => h)

theorem ruleEval (n d : Nat) (p t : M) :
    at2 (Fold.rulePR n d) p t =
      eqv (at1 (Fold.bodyPR d) (F (G p))) O
        (eqv (at1 Fold.numberPR p) O O
          (eqv (at2 (Fold.closurePR n d) p t) O O
            (at2 (Fold.anyPR (eqIf Fold.guardPR (constant 1) (constant 1) (Fold.pairPR d))) p t))) Z := by
  unfold at2 Fold.rulePR
  simp only [eqvE,oneE,constE,Equations.proj,Equations.zero,Aperture.PRA.push,Fin.cases_zero]
  rfl

theorem numberEval (r a : M) :
    at1 Fold.numberPR (row Fold.numberBody r (frame 7 (pairN a O))) = O := by
  let p : E := .proj 0
  let box := right (right p)
  let check (x y : E) := eqIf x y (constant 1) (constant 0)
  let both (x y : E) := eqIf x (constant 1) y (constant 0)
  change at1 (both (check (Graded.Code.tag box) (constant 7))
    (both (check (right (Graded.Code.args box)) (constant 1))
      (check (left (right p)) (constant (formEncode Fold.numberBody)))))
      (row Fold.numberBody r (frame 7 (pairN a O))) = O
  unfold at1
  dsimp only [p,box,check,both]
  simp only [eqvE,constE,clock_model,pra_eval,row,frame,tag,args,
    Aperture.PRA.push,Fin.cases_zero,Equations.proj,fstPair,sndPair]
  simp only [show (lit 1:M) = O from rfl, show (lit 0:M) = Z from rfl]
  repeat' rw [eqvHit _ _ rfl]

theorem numberCertificate (n d : Nat) (r a : M) :
    certified n d (row Fold.numberBody r (frame 7 (pairN a O)))
      (consN (row Fold.numberBody r (frame 7 (pairN a O))) Z) := by
  apply (certificateCons _ _ _ _).mpr
  refine ⟨?_,verifyZero _ _⟩
  rw [ruleEval, numberEval]
  have readBody : F (G (row Fold.numberBody r (frame 7 (pairN a O)))) =
      lit (formEncode Fold.numberBody) := by simp only [row,sndPair,fstPair]
  rw [readBody,ModelBuild.unaryLit]
  have h : Fold.bodyOK d Fold.numberBody := by
    simp [Fold.bodyOK,Fold.numberBody,Form.plain,Form.fits,Form.heightCode,Nat.le_max_right]
  rw [(Fold.bodyPR_exact d Fold.numberBody).mpr h]
  rw [show (lit 1:M) = O from rfl,eqvHit _ _ rfl,eqvHit _ _ rfl]

/-- An actual accepted head is retained even if the tail contains
nonstandard codes. No induction on external lists is used. -/
def scanPR (p : PR 2) : E :=
  let s : E := .proj 0
  let x := left s
  let ys := right s
  chooseZero ys s (eqIf (two p x (hd ys)) (constant 1) s (pair x (tl ys)))

theorem anyHead (p : PR 2) (x y t : M) (h : at2 p x y = O) :
    at2 (Fold.anyPR p) x (consN y t) = O := by
  let w := consN y t
  let s := pairN x w
  have stable : at1 (scanPR p) s = s := by
    unfold at1 scanPR
    simp only [chooseE,eqvE,twoE,constE,pairE,headE,tailE,clock_model,
      Equations.proj,Aperture.PRA.push,Fin.cases_zero,s,w,fstPair,sndPair,headCons,tailCons]
    rw [condNZ (show consN y t ≠ Z from Equations.nz _),h]
    exact eqvHit _ _ rfl
  change at2 (one liveTest (two (iterate (scanPR p)) (.proj 1)
    (pair (.proj 0) (.proj 1)))) x w = O
  unfold at2
  rw [oneE,twoE,pairE,iterE]
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero]
  change at1 liveTest (run (scanPR p) w s) = O
  rw [runStable stable]
  exact live _ _

def unaryPremise (d : Nat) : PR 2 :=
  eqIf Fold.guardPR (constant 1) (constant 1) (Fold.pairPR d)

theorem guardPremise (d : Nat) (p q : M) (h : at2 Fold.guardPR p q = O) :
    at2 (unaryPremise d) p q = O := by
  unfold at2 unaryPremise
  rw [eqvE,constE]
  change eqv (at2 Fold.guardPR p q) O O (at2 (Fold.pairPR d) p q) = O
  rw [eqvHit _ _ h]

/-- The exact unbounded guard check: cached summaries are not assumed
correct by this checker. This deliberately exposes the raw fields. -/
theorem guardEval (r x h m direction age : M) (a : Form)
    (e : linkAt direction Z m age = S r) :
    at2 Fold.guardPR (row a r (guardBox h m direction x))
      (row a age x) = O := by
  let p : E := left (.proj 0)
  let c : E := right (.proj 0)
  let box := right (right p)
  let data := Graded.Code.args box
  let check (x y : E) := eqIf x y (constant 1) (constant 0)
  let both (x y : E) := eqIf x (constant 1) y (constant 0)
  let carried := both (check (left (right c)) (left (right p)))
    (check (right (right c)) (right (right (right data))))
  change at2 (one (both (check (Graded.Code.tag box) (constant 9))
    (both carried (check (Graded.Code.getCode (left (right (right data))) (constant 0)
      (left (right data)) (left c)) (inc (left p))))) (pair (.proj 0) (.proj 1)))
    (row a r (guardBox h m direction x)) (row a age x) = O
  unfold at2
  rw [oneE,pairE]
  simp only [Equations.proj]
  dsimp only [p,c,box,data,check,both,carried]
  change at1 _ (pairN (row a r (guardBox h m direction x)) (row a age x)) = O
  unfold at1
  simp only [eqvE,constE,clock_model,pra_eval,row,guardBox,frame,tag,args,
    Aperture.PRA.push,Fin.cases_zero,Equations.proj,fstPair,sndPair]
  simp only [show (lit 1:M) = O from rfl, show (lit 0:M) = Z from rfl]
  rw [e]
  repeat' rw [eqvHit _ _ rfl]

/-- Add a literal guard row to any accepted certificate in the model. -/
theorem guardCertificate (n d : Nat) (r age h m direction x t : M) (a : Form)
    (ok : Fold.bodyOK d a) (e : linkAt direction Z m age = S r)
    (old : certified n d (row a age x) (consN (row a age x) t)) :
    certified n d (row a r (guardBox h m direction x))
      (consN (row a r (guardBox h m direction x)) (consN (row a age x) t)) := by
  have cv : verify n d (consN (row a age x) t) = O := by
    unfold certified at old
    rw [certificateEval,condNZ (show consN _ _ ≠ Z from Equations.nz _),headCons,eqvHit _ _ rfl] at old
    exact old
  apply (certificateCons _ _ _ _).mpr
  refine ⟨?_,cv⟩
  have guard := guardEval r x h m direction age a e
  have any := anyHead (unaryPremise d) _ _ t (guardPremise d _ _ guard)
  rw [ruleEval]
  have readBody : F (G (row a r (guardBox h m direction x))) = lit (formEncode a) := by
    simp only [row,sndPair,fstPair]
  rw [readBody,ModelBuild.unaryLit,(Fold.bodyPR_exact d a).mpr ok,show (lit 1:M) = O from rfl,eqvHit _ _ rfl]
  change eqv _ O O (eqv _ O O (at2 (Fold.anyPR (unaryPremise d)) _ _)) = O
  rw [any]
  by_cases e1 : at1 Fold.numberPR (row a r (guardBox h m direction x)) = O
  · rw [eqvHit _ _ e1]
  · rw [eqvMiss _ _ e1]
    by_cases e2 : at2 (Fold.closurePR n d) (row a r (guardBox h m direction x))
        (consN (row a age x) t) = O
    · rw [eqvHit _ _ e2]
    · rw [eqvMiss _ _ e2]

/-- Any successful table has the requested head and a checked prior
suffix. No standardness of its numerical code is required. -/
theorem certificateRead (n d : Nat) (p t : M) (h : certified n d p t) :
    ∃ prior, t = consN p prior ∧ verify n d (consN p prior) = O := by
  rcases splitWord t with e | ⟨q,prior,rfl⟩
  · subst t
    unfold certified at h
    rw [certificateEval,condZ] at h
    exact False.elim (Equations.nz _ h.symm)
  · unfold certified at h
    rw [certificateEval,condNZ (show consN _ _ ≠ Z from Equations.nz _),headCons] at h
    by_cases e : q = p
    · subst q
      rw [eqvHit _ _ rfl] at h
      exact ⟨prior,rfl,h⟩
    · rw [eqvMiss _ _ e] at h
      exact False.elim (Equations.nz _ h.symm)

/-- Any numeral supplied by Ask, at any model age, has an actual
accepted fold proof for its guarded boxed numeral. -/
theorem protectedNumber (n d : Nat) (r a : M) :
    ∃ t, certified n d (row Fold.numberBody r
      (protect (lit d) (frame 7 (pairN a O)))) t := by
  let raw := frame 7 (pairN a O)
  have num := numberCertificate n d r a
  have body : Fold.bodyOK d Fold.numberBody := by
    simp [Fold.bodyOK,Fold.numberBody,Form.plain,Form.fits,Form.heightCode,Nat.le_max_right]
  have eq : linkAt Z Z (lit (Graded.Code.link (.shift 0))) r = S r := by
    have hs : (lit (Graded.Code.link (.shift 0)) : M) = shift Z := by
      change lit (Aperture.Batch.encode 0 (Aperture.Batch.encode 0 0)) = shift Z
      rw [litPair,litPair]
      rfl
    rw [hs]
    exact ArrowFloor.Model.shiftId _ _ _
  exact ⟨_,guardCertificate n d r r (lit d) (lit (Graded.Code.link (.shift 0))) Z
    raw Z Fold.numberBody body eq
    (by exact num)⟩

#print axioms protectedNumber
#print axioms certificateRead
#print axioms numberCertificate
#print axioms guardCertificate
#print axioms anyHead
#print axioms verifyCons
#print axioms certificateCons
#print axioms ruleEval
#print axioms numberEval
end Aperture.Graded.Port.Numerical.FoldModel
