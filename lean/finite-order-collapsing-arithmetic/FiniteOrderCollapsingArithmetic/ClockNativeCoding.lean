import OriginalSeedRecoder.Arithmetic.PRAMap
import OriginalSeedRecoder.Arithmetic.PRANative
import OriginalSeedRecoder.Arithmetic.PRASkip
import PRALogic.Completeness

/-! Numerical raw constructor of the canonical clock-native image.
The actual code stores all incidence lists and the canonical support.
The retraction computes digit lengths from that code, rather than keeping
an unexamined duplicate of the source history. All model equations are
proved also at nonstandard PRA indices. -/
namespace FiniteTrace.ClockNative.Coding
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Rows Aperture.PRA.Exec
attribute [local instance] Classical.propDecidable

/-- Access an actual packed word entry in the common PR language. -/
def slotPR {k : Nat} (i w : PR k) : PR k :=
  hd (two (iterate tails) i w)

def widthPR {k : Nat} (w : PR k) : PR k := one Rows.widthCode w

def rangeCode : PR 1 := two (Rows.make (.proj 0)) (.proj 0) .zero

def constCode {k : Nat} (i : PR k) : PR k := inc (pair .zero i)

def constantSupport : PR 1 :=
  two (Rows.make (constCode (.proj 0))) (.proj 0) .zero

def incidenceDigit : PR 2 := one rangeCode (slotPR (.proj 0) (.proj 1))
def decorate : PR 1 := two (Rows.make incidenceDigit) (widthPR (.proj 0)) (.proj 0)

def maxStep : PR 3 :=
  let a := slotPR (.proj 1) (.proj 2)
  ltIf (.proj 0) a a (.proj 0)

def maxScan : PR 2 := .recN .zero maxStep
def maxCode : PR 1 := two maxScan (widthPR (.proj 0)) (.proj 0)

def historyLabel {k : Nat} (g d w : PR k) := inc (pair .zero (pair (pair g d) w))
def collapseCode {k : Nat} (l s : PR k) := inc (pair (constant 1) (pair l s))

/-- Input is the exact literal rootless clock seat pair(g,cons(d,word)). -/
def markerCode : PR 1 :=
  let g := one first (.proj 0)
  let dw := one second (.proj 0)
  let d := hd dw
  let w := tl dw
  collapseCode (historyLabel g d (one decorate w))
    (one constantSupport (one maxCode w))

def labelPR {k : Nat} (t : PR k) := one first (one second (one pred t))
def supportPR {k : Nat} (t : PR k) := one second (one second (one pred t))
def labelPayload {k : Nat} (t : PR k) := one second (one pred (labelPR t))
def labelsWord {k : Nat} (t : PR k) := one second (labelPayload t)
def labelsGD {k : Nat} (t : PR k) := one first (labelPayload t)

def lengthsDigit : PR 2 := widthPR (slotPR (.proj 0) (.proj 1))
def lengthsCode : PR 1 := two (Rows.make lengthsDigit) (widthPR (.proj 0)) (.proj 0)

def decodeSeat : PR 1 :=
  let gd := labelsGD (.proj 0)
  pair (one first gd)
    (inc (pair (one second gd) (one lengthsCode (labelsWord (.proj 0)))))

variable {M : Type} [Ops M] [Model M]

theorem slot_at (i w : M) :
    at2 (slotPR (.proj 0) (.proj 1)) i w = Rows.slot i w := by
  unfold at2 slotPR
  rw [headE,twoE,Equations.proj,Equations.proj,iterE]
  rfl

theorem range_at (n : M) : at1 rangeCode n = at2 (Rows.make (.proj 0)) n Z := by
  unfold at1 rangeCode
  rw [twoE,Equations.proj,Equations.zero]
  rfl

theorem range_width (n : M) : Rows.width (at1 rangeCode n) = n := by
  rw [range_at,makeWidth]

theorem range_slot {n i : M} (h : i<ₚ n) :
    Rows.slot i (at1 rangeCode n) = i := by
  rw [range_at,makeSlot _ _ h]
  unfold at2
  rw [Equations.proj]
  rfl

theorem support_at (n : M) :
    at1 constantSupport n = at2 (Rows.make (constCode (.proj 0))) n Z := by
  unfold at1 constantSupport
  rw [twoE,Equations.proj,Equations.zero]
  rfl

theorem support_width (n : M) : Rows.width (at1 constantSupport n) = n := by
  rw [support_at,makeWidth]

theorem support_slot {n i : M} (h : i<ₚ n) :
    Rows.slot i (at1 constantSupport n) = S (pairN Z i) := by
  rw [support_at,makeSlot _ _ h]
  unfold at2 constCode
  rw [incE,pairE,Equations.zero,Equations.proj]; rfl

theorem decorate_at (w : M) :
    at1 decorate w = at2 (Rows.make incidenceDigit) (Rows.width w) w := by
  unfold at1 decorate widthPR Rows.width
  rw [twoE,oneE,Equations.proj]; rfl

theorem decorate_width (w : M) : Rows.width (at1 decorate w) = Rows.width w := by
  rw [decorate_at,makeWidth]

theorem decorate_slot {i w : M} (h : i<ₚ Rows.width w) :
    Rows.slot i (at1 decorate w) = at1 rangeCode (Rows.slot i w) := by
  rw [decorate_at,makeSlot _ _ h]
  unfold at2 incidenceDigit
  rw [oneE]
  exact congrArg (at1 rangeCode) (slot_at i w)

theorem max_zero (w : M) : at2 maxScan Z w = Z := by
  unfold at2 maxScan;rw [Equations.recZ,Equations.zero]

theorem max_succ (i w : M) :
    at2 maxScan (S i) w =
      if at2 maxScan i w <ₚ Rows.slot i w then Rows.slot i w else at2 maxScan i w := by
  unfold at2
  conv => lhs; unfold maxScan; rw [Equations.recS]
  change Aperture.PRA.eval maxStep (push (Aperture.PRA.eval maxScan (push i (push w Fin.elim0)))
    (push i (push w Fin.elim0))) = _
  unfold maxStep
  rw [Exec.lessE]
  have hs : Aperture.PRA.eval (slotPR (.proj 1) (.proj 2) : PR 3)
      (push (Aperture.PRA.eval maxScan (push i (push w Fin.elim0))) (push i (push w Fin.elim0))) =
      Rows.slot i w := by
    unfold slotPR
    rw [headE,twoE,Equations.proj,Equations.proj,iterE]
    rfl
  rw [hs,Equations.proj]
  change less (at2 maxScan i w) (Rows.slot i w) (Rows.slot i w) (at2 maxScan i w) =
    if at2 maxScan i w<ₚ Rows.slot i w then Rows.slot i w else at2 maxScan i w
  by_cases h : at2 maxScan i w <ₚ Rows.slot i w
  · rw [Exec.small h,ite_eq_left h]
  · have he : Rows.slot i w ≤ₚ at2 maxScan i w := by
      rcases leOrLt (Rows.slot i w) (at2 maxScan i w) with he|he
      · exact he
      · exact False.elim (h he)
    rw [Exec.large he,ite_eq_right h]

theorem max_at (w : M) : at1 maxCode w = at2 maxScan (Rows.width w) w := by
  unfold at1 maxCode widthPR Rows.width
  rw [twoE,oneE,Equations.proj]; rfl


theorem max_prev_le (i w : M) : at2 maxScan i w ≤ₚ at2 maxScan (S i) w := by
  rw [max_succ]
  split
  · rename_i h
    exact leTrans (leStep _) h
  · exact leR _

theorem max_here_le (i w : M) : Rows.slot i w ≤ₚ at2 maxScan (S i) w := by
  rw [max_succ]
  split
  · exact leR _
  · rename_i h
    rcases leOrLt (Rows.slot i w) (at2 maxScan i w) with e|e
    · exact e
    · exact False.elim (h e)

theorem max_all (n w i : M) (hi : i<ₚ n) : Rows.slot i w ≤ₚ at2 maxScan n w := by
  revert hi
  refine Model.induction (fun j => i<ₚ j → Rows.slot i w ≤ₚ at2 maxScan j w)
    (by pra_matrix) ?_ ?_ n
  · intro h
    exact False.elim (noSuccZ _ h)
  · intro j ih h
    rcases ltOrEq (lePred h) with h|rfl
    · exact leTrans (ih h) (max_prev_le j w)
    · exact max_here_le _ _

/-- A bounded maximum scan has an explicit witness index. The invariant
uses quantifier-free induction even at internal nonstandard lengths. -/
def argmaxScan : PR 2 :=
  .recN .zero (ltIf (two maxScan (.proj 1) (.proj 2))
    (slotPR (.proj 1) (.proj 2)) (.proj 1) (.proj 0))

theorem argmax_zero (w : M) : at2 argmaxScan Z w = Z := by
  unfold at2 argmaxScan
  rw [Equations.recZ,Equations.zero]

theorem argmax_succ (i w : M) :
    at2 argmaxScan (S i) w =
      if at2 maxScan i w<ₚ Rows.slot i w then i else at2 argmaxScan i w := by
  unfold at2
  conv => lhs; unfold argmaxScan; rw [Equations.recS]
  rw [Exec.lessE]
  simp only [twoE,Equations.proj]
  have hs : Aperture.PRA.eval (slotPR (.proj 1) (.proj 2) : PR 3)
      (push (at2 argmaxScan i w) (push i (push w Fin.elim0))) =
      Rows.slot i w := by
    unfold slotPR
    rw [headE,twoE,Equations.proj,Equations.proj,iterE]
    rfl
  change less (at2 maxScan i w)
    (Aperture.PRA.eval (slotPR (.proj 1) (.proj 2) : PR 3)
      (push (at2 argmaxScan i w) (push i (push w Fin.elim0)))) i (at2 argmaxScan i w) = _
  rw [hs]
  by_cases h : at2 maxScan i w<ₚ Rows.slot i w
  · rw [Exec.small h]
    exact (ite_eq_left h).symm
  · have e : Rows.slot i w ≤ₚ at2 maxScan i w := by
      rcases leOrLt (Rows.slot i w) (at2 maxScan i w) with e|e
      · exact e
      · exact False.elim (h e)
    rw [Exec.large e]
    exact (ite_eq_right h).symm

theorem argmax_correct (n w : M) :
    at2 maxScan n w ≠ Z → at2 argmaxScan n w<ₚ n ∧
      Rows.slot (at2 argmaxScan n w) w = at2 maxScan n w := by
  refine Model.induction (fun k => at2 maxScan k w ≠ Z →
    at2 argmaxScan k w<ₚ k ∧ Rows.slot (at2 argmaxScan k w) w = at2 maxScan k w)
    (by unfold Rows.slot Exec.getAt; pra_matrix) ?_ ?_ n
  · rw [max_zero]
    intro h
    exact False.elim (h rfl)
  · intro i ih
    rw [max_succ,argmax_succ]
    by_cases h : at2 maxScan i w<ₚ Rows.slot i w
    · rw [ite_eq_left h,ite_eq_left h]
      exact fun _ => ⟨leR _,rfl⟩
    · rw [ite_eq_right h,ite_eq_right h]
      intro hn
      exact ⟨leTrans (ih hn).1 (leStep _),(ih hn).2⟩

/-- Every incidence index in the actual canonical word is bounded by
the actual support length. Every in-range support index occurs, with a
witness supplied by argmax, not by an external finite-list argument. -/
theorem canonical_bounds (w i j : M)
    (hi : i<ₚ Rows.width (at1 decorate w))
    (hj : j<ₚ Rows.width (Rows.slot i (at1 decorate w))) :
    Rows.slot j (Rows.slot i (at1 decorate w)) <ₚ Rows.width (at1 constantSupport (at1 maxCode w)) := by
  rw [decorate_width] at hi
  rw [decorate_slot hi,range_width] at hj
  rw [decorate_slot hi,range_slot hj,support_width,max_at]
  exact leTrans hj (max_all (Rows.width w) w i hi)

theorem canonical_coverage (w j : M)
    (hj : j<ₚ Rows.width (at1 constantSupport (at1 maxCode w))) :
    ∃ i, i<ₚ Rows.width (at1 decorate w) ∧
      j<ₚ Rows.width (Rows.slot i (at1 decorate w)) ∧
      Rows.slot j (Rows.slot i (at1 decorate w)) = j := by
  rw [support_width,max_at] at hj
  have hn : at2 maxScan (Rows.width w) w ≠ Z := fun e => noSuccZ _ (e ▸ hj)
  obtain ⟨hi,hm⟩ := argmax_correct (Rows.width w) w hn
  refine ⟨at2 argmaxScan (Rows.width w) w,?_⟩
  rw [decorate_width,decorate_slot hi,range_width,hm]
  exact ⟨hi,hj,range_slot hj⟩

theorem lengths_at (w : M) :
    at1 lengthsCode w = at2 (Rows.make lengthsDigit) (Rows.width w) w := by
  unfold at1 lengthsCode widthPR Rows.width
  rw [twoE,oneE,Equations.proj]; rfl

theorem lengths_width (w : M) : Rows.width (at1 lengthsCode w) = Rows.width w := by
  rw [lengths_at,makeWidth]

theorem lengths_slot {i w : M} (h : i<ₚ Rows.width w) :
    Rows.slot i (at1 lengthsCode w) = Rows.width (Rows.slot i w) := by
  rw [lengths_at,makeSlot _ _ h]
  unfold at2 lengthsDigit widthPR
  rw [oneE]
  exact congrArg Rows.width (slot_at i w)

/-- Equality of row widths and all in-range entries reconstructs the
actual paired word in every PRA model. -/
theorem wordExt (u v : M) (hw : Rows.width u = Rows.width v)
    (hs : ∀ i, i<ₚ Rows.width u → Rows.slot i u = Rows.slot i v) : u=v := by
  let n := Rows.width u
  have aux : ∀ j, j≤ₚ n → Rows.drop (n⊖ₚ j) u = Rows.drop (n⊖ₚ j) v := by
    refine Model.induction _ (by unfold n; pra_matrix) ?_ ?_
    · intro _
      rw [subZ,show n=Rows.width u from rfl,widthEnd,hw,widthEnd]
    · intro j ih hit
      let i := n⊖ₚ S j
      have hi : i<ₚ n := reflectLt hit
      have ht := hs i hi
      have eq : tail (Rows.drop i u) = tail (Rows.drop i v) := by
        rw [← dropS,← dropS]
        exact (by simpa [i,ltDiff hit] using ih (leTrans (leStep _) hit))
      have hu : Rows.drop i u ≠ Z := bounds.mp hi
      have hv : Rows.drop i v ≠ Z := bounds.mp (by unfold inBounds; rw [← hw]; exact hi)
      rcases Specialize.split (Rows.drop i u) with e|⟨a,b,e⟩
      · exact False.elim (hu e)
      rcases Specialize.split (Rows.drop i v) with f|⟨c,d,f⟩
      · exact False.elim (hv f)
      change head (Rows.drop i u) = head (Rows.drop i v) at ht
      rw [e,f,headCons,headCons] at ht
      rw [e,f,tailCons,tailCons] at eq
      rw [e,f,ht,eq]
  have e := aux n (leR n)
  rw [subSelf,dropZ,dropZ] at e
  exact e

theorem lengths_decorate (w : M) : at1 lengthsCode (at1 decorate w) = w := by
  apply wordExt
  · rw [lengths_width,decorate_width]
  · intro i hi
    rw [lengths_width,decorate_width] at hi
    rw [lengths_slot (by rw [decorate_width];exact hi),decorate_slot hi,range_width]

theorem marker_at (g d w : M) :
    at1 markerCode (seat g d w) =
      S (pairN O (pairN (S (pairN Z (pairN (pairN g d) (at1 decorate w))))
        (at1 constantSupport (at1 maxCode w)))) := by
  unfold at1 markerCode seat collapseCode historyLabel
  simp only [pra_eval,push,Fin.cases_zero,lit,O,consN]
  change S (pairN O (pairN (S (pairN Z (pairN (pairN g (head (consN d w)))
    (at1 decorate (tail (consN d w)))))) (at1 constantSupport (at1 maxCode (tail (consN d w)))))) = _
  rw [headCons,tailCons]
  rfl

theorem decode_marker (g d w : M) :
    at1 decodeSeat (at1 markerCode (seat g d w)) = seat g d w := by
  rw [marker_at]
  unfold at1 decodeSeat seat
  simp only [labelsGD,labelsWord,labelPayload,labelPR,pra_eval,push,Fin.cases_zero,
    predS,fstPair,sndPair,consN,O]
  change pairN g (consN d (at1 lengthsCode (at1 decorate w))) = pairN g (consN d w)
  rw [lengths_decorate]

#print axioms range_width
#print axioms range_slot
#print axioms support_slot
#print axioms decorate_slot
#print axioms lengths_decorate
#print axioms marker_at
#print axioms decode_marker
end FiniteTrace.ClockNative.Coding

#print axioms FiniteTrace.ClockNative.Coding.max_all
#print axioms FiniteTrace.ClockNative.Coding.argmax_correct
#print axioms FiniteTrace.ClockNative.Coding.canonical_bounds
#print axioms FiniteTrace.ClockNative.Coding.canonical_coverage
