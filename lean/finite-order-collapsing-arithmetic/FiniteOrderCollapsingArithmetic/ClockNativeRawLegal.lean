import FiniteOrderCollapsingArithmetic.ClockNativeRawCompare

/-!
Raw legality computed *after* raw comparison. Each support
subterm must pass the smaller-code legality table; adjacent supports
must increase in the raw comparator. Incidence lists must increase
strictly, lie in the support, and cover it. The actual clock scan
checks the word of incidence lengths. All scans are primitive
recursive and their canonical-image correctness is model-generic.
-/
namespace FiniteTrace.ClockNative.Raw
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Rows Aperture.PRA.Exec
open Coding FiniteTrace.PRCourse
attribute [local instance] Classical.propDecidable

def badSupportEntry : PR 2 :=
  let i : PR 2 := .proj 0
  let p : PR 2 := .proj 1
  let xs := f1 p
  let env := f2 p
  let a := slotPR i xs
  eqIf (two lookup a env) (constant 1)
    (ltIf (inc i) (widthPR xs)
      (eqIf (two compareCode a (slotPR (inc i) xs)) (constant 1) .zero (constant 1))
      .zero)
    (constant 1)

def badSupport {k : Nat} (xs env : PR k) :=
  two (firstNonzero badSupportEntry) (widthPR xs) (pair xs env)

def badIncEntry : PR 2 :=
  let i : PR 2 := .proj 0
  let p : PR 2 := .proj 1
  let u := f1 p
  let n := f2 p
  let a := slotPR i u
  ltIf a n (ltIf (inc i) (widthPR u) (ltIf a (slotPR (inc i) u) .zero (constant 1)) .zero)
    (constant 1)

def badInc {k : Nat} (u n : PR k) :=
  two (firstNonzero badIncEntry) (widthPR u) (pair u n)

def badWordEntry : PR 2 :=
  let i : PR 2 := .proj 0
  let p : PR 2 := .proj 1
  badInc (slotPR i (f1 p)) (f2 p)

def badWord {k : Nat} (w n : PR k) :=
  two (firstNonzero badWordEntry) (widthPR w) (pair w n)

def hitIncEntry : PR 2 :=
  let i : PR 2 := .proj 0
  let p : PR 2 := .proj 1
  eqIf (slotPR i (f1 p)) (f2 p) (constant 1) .zero

def hitInc {k : Nat} (u j : PR k) :=
  two (firstNonzero hitIncEntry) (widthPR u) (pair u j)

def hitWordEntry : PR 2 :=
  let i : PR 2 := .proj 0
  let p : PR 2 := .proj 1
  hitInc (slotPR i (f1 p)) (f2 p)

def hitWord {k : Nat} (w j : PR k) :=
  two (firstNonzero hitWordEntry) (widthPR w) (pair w j)

def missingEntry : PR 2 :=
  chooseZero (hitWord (.proj 1) (.proj 0)) (constant 1) .zero

def missingCoverage {k : Nat} (w n : PR k) :=
  two (firstNonzero missingEntry) n w

def legalStep : PR 2 :=
  let t : PR 2 := .proj 0
  let env := pair t (.proj 1)
  let l := labelPR t
  let xs := supportPR t
  let w := f2 (payload l)
  let n := widthPR xs
  chooseZero t .zero
    (chooseZero (tag t) (constant 1)
      (eqIf (tag t) (constant 1)
        (chooseZero l .zero
          (chooseZero (badSupport xs env)
            (chooseZero (tag l)
              (chooseZero (badWord w n)
                (chooseZero (missingCoverage w n)
                  (chooseZero (one Aperture.Graded.Wide.literalValid (one decodeSeat t)) .zero (constant 1))
                  .zero)
                .zero)
              (eqIf (tag l) (constant 1) (chooseZero xs (constant 1) .zero) .zero))
            .zero))
        .zero))

def legalCode : PR 1 := course legalStep

/-- Strict comparison only of legal raw codes. The underlying
comparison is the raw table, and legality is a separate course. -/
def strictCode : PR 2 :=
  eqIf (one legalCode (.proj 0)) (constant 1)
    (eqIf (one legalCode (.proj 1)) (constant 1)
      (eqIf (two compareCode (.proj 0) (.proj 1)) (constant 1) (constant 1) .zero)
      .zero)
    .zero

variable {M : Type} [Ops M] [Model M]

def badSupportM (xs env : M) := at2 (firstNonzero badSupportEntry) (Rows.width xs) (pairN xs env)
def badIncM (u n : M) := at2 (firstNonzero badIncEntry) (Rows.width u) (pairN u n)
def badWordM (w n : M) := at2 (firstNonzero badWordEntry) (Rows.width w) (pairN w n)
def hitIncM (u j : M) := at2 (firstNonzero hitIncEntry) (Rows.width u) (pairN u j)
def hitWordM (w j : M) := at2 (firstNonzero hitWordEntry) (Rows.width w) (pairN w j)
def missingM (w n : M) := at2 (firstNonzero missingEntry) n w

theorem badSupport_eval {k : Nat} (xs env : PR k) (v : Fin k → M) :
    Aperture.PRA.eval (badSupport xs env) v =
      badSupportM (Aperture.PRA.eval xs v) (Aperture.PRA.eval env v) := by
  unfold badSupport badSupportM
  rw [twoE,width_eval,pairE]

theorem badInc_eval {k : Nat} (u n : PR k) (v : Fin k → M) :
    Aperture.PRA.eval (badInc u n) v =
      badIncM (Aperture.PRA.eval u v) (Aperture.PRA.eval n v) := by
  unfold badInc badIncM
  rw [twoE,width_eval,pairE]

theorem badWord_eval {k : Nat} (w n : PR k) (v : Fin k → M) :
    Aperture.PRA.eval (badWord w n) v =
      badWordM (Aperture.PRA.eval w v) (Aperture.PRA.eval n v) := by
  unfold badWord badWordM
  rw [twoE,width_eval,pairE]

theorem hitInc_eval {k : Nat} (u j : PR k) (v : Fin k → M) :
    Aperture.PRA.eval (hitInc u j) v =
      hitIncM (Aperture.PRA.eval u v) (Aperture.PRA.eval j v) := by
  unfold hitInc hitIncM
  rw [twoE,width_eval,pairE]

theorem hitWord_eval {k : Nat} (w j : PR k) (v : Fin k → M) :
    Aperture.PRA.eval (hitWord w j) v =
      hitWordM (Aperture.PRA.eval w v) (Aperture.PRA.eval j v) := by
  unfold hitWord hitWordM
  rw [twoE,width_eval,pairE]

theorem missing_eval {k : Nat} (w n : PR k) (v : Fin k → M) :
    Aperture.PRA.eval (missingCoverage w n) v =
      missingM (Aperture.PRA.eval w v) (Aperture.PRA.eval n v) := by
  unfold missingCoverage missingM
  rw [twoE]

omit [Model M] in
theorem legal_at (t : M) : at1 legalCode t = courseM legalStep t := rfl

theorem legal_constant (i : M) : at1 legalCode (constantM i) = O := by
  rw [legal_at,courseEqM]
  unfold at2 legalStep tag f1
  simp only [pra_eval,push,Fin.cases_zero,predS,fstPair,O,lit]

theorem badSupportEntry_eval (i xs env : M) :
    at2 badSupportEntry i (pairN xs env) =
      eqv (at2 lookup (Rows.slot i xs) env) O
        (less (S i) (Rows.width xs)
          (eqv (at2 compareCode (Rows.slot i xs) (Rows.slot (S i) xs)) O Z O) Z)
        O := by
  unfold at2 badSupportEntry f1 f2
  simp only [Exec.eqvE,Exec.lessE,slot_eval,width_eval,pra_eval,push,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ,Fin.cases_zero,fstPair,sndPair,O,lit]
  rfl

theorem badSupport_canonical (l n : M) :
    let xs := at1 constantSupport n
    let t := collapseM l xs
    badSupportM xs (pairN t (tableM legalStep t)) = Z := by
  intro xs t
  unfold badSupportM
  apply firstNonzero_all
  intro i hi
  rw [badSupportEntry_eval]
  have hsmall : Rows.slot i xs <ₚ t := support_child_lt l xs i hi
  have hlegal : at2 lookup (Rows.slot i xs) (pairN t (tableM legalStep t)) = O := by
    rw [lookup_correct_for _ _ _ hsmall,← legal_at]
    have hi' : i<ₚ n := by rw [← support_width n]; exact hi
    rw [show Rows.slot i xs = constantM i from support_slot hi',legal_constant]
  rw [Exec.eqvHit _ _ hlegal]
  by_cases h : S i<ₚ Rows.width xs
  · rw [Exec.small h]
    have hi' : i<ₚ n := by rw [← support_width n]; exact hi
    have hs' : S i<ₚ n := by rw [← support_width n]; exact h
    rw [show Rows.slot i xs = constantM i from support_slot hi',
      show Rows.slot (S i) xs = constantM (S i) from support_slot hs',compare_constants]
    have hc : numCmpM i (S i) = O := by
      unfold numCmpM
      rw [ite_eq_left (show i<ₚ S i from leR _)]
    exact Exec.eqvHit _ _ hc
  · have he : Rows.width xs ≤ₚ S i := by
      rcases leOrLt (Rows.width xs) (S i) with e|e
      · exact e
      · exact False.elim (h e)
    rw [Exec.large he]

theorem badIncEntry_eval (i u n : M) :
    at2 badIncEntry i (pairN u n) =
      less (Rows.slot i u) n
        (less (S i) (Rows.width u) (less (Rows.slot i u) (Rows.slot (S i) u) Z O) Z) O := by
  unfold at2 badIncEntry f1 f2
  simp only [Exec.lessE,slot_eval,width_eval,pra_eval,push,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ,Fin.cases_zero,fstPair,sndPair,O,lit]

theorem badInc_range (a n : M) (h : a≤ₚ n) :
    badIncM (at1 rangeCode a) n = Z := by
  unfold badIncM
  apply firstNonzero_all
  intro i hi
  rw [range_width] at hi
  rw [badIncEntry_eval,range_slot hi,Exec.small (leTrans hi h),range_width]
  by_cases ht : S i<ₚ a
  · rw [Exec.small ht,range_slot ht,Exec.small (leR (S i))]
  · have e : a≤ₚ S i := by
      rcases leOrLt a (S i) with e|e
      · exact e
      · exact False.elim (ht e)
    rw [Exec.large e]

theorem badWordEntry_eval (i w n : M) :
    at2 badWordEntry i (pairN w n) = badIncM (Rows.slot i w) n := by
  unfold at2 badWordEntry f1 f2
  simp only [badInc_eval,slot_eval,pra_eval,push,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ,Fin.cases_zero,fstPair,sndPair]

theorem badWord_canonical (w : M) : badWordM (at1 decorate w) (at1 maxCode w) = Z := by
  unfold badWordM
  apply firstNonzero_all
  intro i hi
  rw [decorate_width] at hi
  rw [badWordEntry_eval,decorate_slot hi]
  apply badInc_range
  rw [max_at]
  exact max_all (Rows.width w) w i hi

theorem hitIncEntry_eval (i u j : M) :
    at2 hitIncEntry i (pairN u j) = eqv (Rows.slot i u) j O Z := by
  unfold at2 hitIncEntry f1 f2
  simp only [Exec.eqvE,slot_eval,pra_eval,push,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ,Fin.cases_zero,fstPair,sndPair,O,lit]

theorem hitInc_range (a j : M) (h : j<ₚ a) :
    hitIncM (at1 rangeCode a) j ≠ Z := by
  unfold hitIncM
  apply firstNonzero_some (i := j)
  · rw [range_width]; exact h
  · rw [hitIncEntry_eval,range_slot h,Exec.eqvHit _ _ rfl]
    exact Equations.nz _

theorem hitWordEntry_eval (i w j : M) :
    at2 hitWordEntry i (pairN w j) = hitIncM (Rows.slot i w) j := by
  unfold at2 hitWordEntry f1 f2
  simp only [hitInc_eval,slot_eval,pra_eval,push,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ,Fin.cases_zero,fstPair,sndPair]

theorem hitWord_canonical (w j : M) (h : j<ₚ at1 maxCode w) :
    hitWordM (at1 decorate w) j ≠ Z := by
  rw [max_at] at h
  have hn : at2 maxScan (Rows.width w) w≠Z := fun e => noSuccZ _ (e ▸ h)
  obtain ⟨hi,hm⟩ := argmax_correct (Rows.width w) w hn
  unfold hitWordM
  apply firstNonzero_some (i := at2 argmaxScan (Rows.width w) w)
  · rw [decorate_width]; exact hi
  · rw [hitWordEntry_eval,decorate_slot hi,hm]
    exact hitInc_range _ _ h

theorem missingEntry_eval (i w : M) : at2 missingEntry i w = cond (hitWordM w i) O Z := by
  unfold at2 missingEntry
  simp only [hitWord_eval,pra_eval,push,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ,Fin.cases_zero,O,lit]

theorem missing_canonical (w : M) : missingM (at1 decorate w) (at1 maxCode w) = Z := by
  unfold missingM
  apply firstNonzero_all
  intro i hi
  rw [missingEntry_eval,condNZ (hitWord_canonical w i hi)]

theorem legalStep_history (g d w xs tab : M) :
    let label := S (pairN Z (pairN (pairN g d) w))
    let t := collapseM label xs
    at2 legalStep t tab =
      cond (badSupportM xs (pairN t tab))
        (cond (badWordM w (Rows.width xs))
          (cond (missingM w (Rows.width xs))
            (cond (at1 Aperture.Graded.Wide.literalValid (at1 decodeSeat t)) Z O) Z) Z) Z := by
  dsimp only
  unfold at2 legalStep tag payload f1 f2 labelPR supportPR
  simp only [badSupport_eval,badWord_eval,missing_eval,width_eval,Exec.eqvE,pra_eval,push,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ,Fin.cases_zero,predS,
    fstPair,sndPair,O,lit,condS,condZ,Exec.eqvHit]

theorem legal_marker (g d w : M)
    (ok : at1 Aperture.Graded.Wide.literalValid (seat g d w) ≠ Z) :
    at1 legalCode (at1 markerCode (seat g d w)) = O := by
  rw [legal_at,courseEqM]
  let t := at1 markerCode (seat g d w)
  let label := S (pairN Z (pairN (pairN g d) (at1 decorate w)))
  have ht : t=collapseM label (at1 constantSupport (at1 maxCode w)) := marker_at g d w
  change at2 legalStep t (tableM legalStep t)=O
  rw [ht] -- applies to t and actual table
  rw [legalStep_history]
  rw [badSupport_canonical,support_width,badWord_canonical,missing_canonical,condZ,condZ,condZ]
  rw [← ht,show at1 decodeSeat t=seat g d w from decode_marker g d w,condNZ ok]

theorem strict_marker (g d w v : M)
    (hw : at1 Aperture.Graded.Wide.literalValid (seat g d w)≠Z)
    (hv : at1 Aperture.Graded.Wide.literalValid (seat g d v)≠Z)
    (long : Rows.width w<ₚ Rows.width v)
    (common : ∀ i, i<ₚ Rows.width w → Rows.slot i v = Rows.slot i w) :
    at2 strictCode (at1 markerCode (seat g d v)) (at1 markerCode (seat g d w)) = O := by
  unfold at2 strictCode
  simp only [Exec.eqvE,oneE,twoE,Equations.proj,push,Fin.cases_zero,
    show (1:Fin 2) = Fin.succ 0 from rfl,Fin.cases_succ]
  rw [legal_marker _ _ _ hv,legal_marker _ _ _ hw,raw_marker_extension _ _ _ _ long common]
  simp only [pra_eval,lit,O,Exec.eqvHit]

#print axioms legal_constant
#print axioms badSupport_canonical
#print axioms badWord_canonical
#print axioms missing_canonical
#print axioms legal_marker
#print axioms strict_marker
end FiniteTrace.ClockNative.Raw
