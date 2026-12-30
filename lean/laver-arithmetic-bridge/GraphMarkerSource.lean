import GraphMarkerPRA

namespace Aperture.MarkerAddress.Graph.Source
open Aperture.PRA Aperture.PRA.Rows Aperture.PRA.Exec Bridge Code
open Aperture.MarkerAddress.Graph.Model Aperture.MarkerAddress.Model
open Aperture.Graded.PrimitiveDescent.Encoded
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

/-- Leading grade and width, then the actual original clock digits. -/
def fullDigit : PR 2 :=
  let n : PR 2 := .proj 0
  let seed : PR 2 := .proj 1
  chooseZero n (one first (one second seed))
    (chooseZero (one pred n) (one first seed)
      (hd (two reverseDigits (one pred n) seed)))

theorem fullZero (x : X) : at2 fullDigit Z x = F (G x) := by
  unfold at2 fullDigit
  simp only [pra_eval,PRA.push,Fin.cases_zero]
  rfl

theorem fullOne (x : X) : at2 fullDigit (S Z) x = F x := by
  unfold at2 fullDigit
  simp only [pra_eval,PRA.push,Fin.cases_zero]
  rfl

theorem fullEvent (x n : X) : at2 fullDigit (S (S n)) x = History.event reverseDigits x n := by
  unfold at2 fullDigit
  simp only [pra_eval,PRA.push,Fin.cases_zero]
  rfl

def fullWord : PR 2 := Rows.make fullDigit

theorem traceTab (x : X) : Rows.Tabulates (fun n => at2 reverseDigits n x)
    (fun n => History.event reverseDigits x n) :=
  ⟨by pra_matrix,(privateTrace x).start,(privateTrace x).snoc⟩

theorem oldWordEq (x n : X) : History.word reverseDigits x n =
    Rows.complete (fun i => at2 reverseDigits i x) n := by
  unfold Rows.complete History.word History.part
  rw [reverseMany]

theorem oldWidth (x n : X) : width (History.word reverseDigits x n) = n := by
  rw [oldWordEq]
  exact (traceTab x).completeWidth n

theorem oldSlot (x n i : X) (h : i <ₚ n) :
    slot i (History.word reverseDigits x n) = History.event reverseDigits x i := by
  rw [oldWordEq]
  exact (traceTab x).completeSlot h

theorem fullWordExact (x n : X) : at2 fullWord (S (S n)) x = S (at2 allGrades n x) := by
  rw [allAt]
  change at2 (Rows.make fullDigit) (S (S n)) x =
    consN (F (G x)) (consN (F x) (History.word reverseDigits x n))
  apply wordExt
  · rw [makeWidth,widthCons,widthCons,oldWidth]
  · intro i h
    rw [makeWidth] at h
    rw [makeSlot fullDigit x h]
    rcases casesZS i with rfl|⟨j,rfl⟩
    · rw [fullZero,slotZ]
    · rcases casesZS j with rfl|⟨k,rfl⟩
      · rw [fullOne,slotS,slotZ]
      · rw [fullEvent,slotS,slotS,oldSlot _ _ _ (lePred (lePred h))]

/-- On an invalid parent, the original numerical comparator permits only
invalid children with strictly smaller numerical codes. -/
theorem badStep (v w : X)
    (h : at2 Graded.Wide.literal v w = O)
    (bad : at1 Graded.Wide.literalValid w = Z) :
    at1 Graded.Wide.literalValid v = Z ∧ v <ₚ w := by
  unfold at2 Graded.Wide.literal at h
  simp only [pra_eval,PRA.push,Fin.cases_zero] at h
  rw [Exec.lessE] at h
  simp only [Equations.proj,incE,Equations.zero] at h
  have e : Fin.cases v (PRA.push w Fin.elim0) (1 : Fin 2) = w := rfl
  rw [e] at h
  change cond (at1 Graded.Wide.literalValid v)
    (cond (at1 Graded.Wide.literalValid w) (Exec.less v w O Z) O)
    (cond (at1 Graded.Wide.literalValid w) Z _) = O at h
  rw [bad,condZ,condZ] at h
  by_cases p : at1 Graded.Wide.literalValid v = Z
  · rw [p,condZ] at h
    refine ⟨p,?_⟩
    rcases leOrLt w v with a|a
    · rw [Exec.large a] at h
      exact False.elim (Equations.nz Z h.symm)
    · exact a
  · rw [condNZ p] at h
    exact False.elim (Equations.nz Z h.symm)

/-- Any arbitrary-model infinite sequence strictly decreasing in the
original literal order consists entirely of legal codes. This uses
quantifier-free induction on the numeric invalid initial block. -/
theorem legalAll (c : PR 2) (x : X)
    (desc : ∀ n, at2 Graded.Wide.literal (at2 c (S n) x) (at2 c n x) = O) :
    ∀ n, at1 Graded.Wide.literalValid (at2 c n x) ≠ Z := by
  intro n bad
  have h : ∀ i, at1 Graded.Wide.literalValid (at2 c (n ⊕ₚ i) x) = Z ∧
      at2 c (n ⊕ₚ i) x ⊕ₚ i ≤ₚ at2 c n x := by
    refine Aperture.PRA.Model.induction _ (by pra_matrix) ?_ ?_
    · rw [addZ,addZ]
      exact ⟨bad,leR _⟩
    · intro i ih
      rw [addS]
      obtain ⟨hb,lt⟩ := badStep _ _ (desc (n ⊕ₚ i)) ih.1
      refine ⟨hb,?_⟩
      rw [addS,← addSucc]
      exact leTrans (leAddRight lt _) ih.2
  let v := at2 c n x
  have e := (h (S v)).2
  have impossible : S v ≤ₚ v := leTrans (leParts' _ _) e
  exact notLT v impossible


/-- The initial grade choice is real even before a width is selected. -/
theorem firstWord (x : X) : at2 fullWord (S Z) x = consN (F (G x)) Z := by
  change at2 (Rows.make fullDigit) (S Z) x = _
  apply wordExt
  · rw [makeWidth,widthCons,widthNil]
  · intro i hi
    rw [makeWidth] at hi
    rw [makeSlot fullDigit x hi]
    rcases casesZS i with rfl|⟨j,rfl⟩
    · rw [fullZero,slotZ]
    · exact False.elim (noSuccZ j (lePred hi))

theorem fullLegal (x : X)
    (desc : ∀ n, at2 Graded.Wide.literal (at2 allGrades (S n) x) (at2 allGrades n x) = O) :
    ∀ n, at1 Graded.Wide.literalValid (P (at2 fullWord (S n) x)) ≠ Z := by
  have all := legalAll allGrades x desc
  intro n
  rcases casesZS n with rfl|⟨j,rfl⟩
  · rw [firstWord,consN,predS]
    unfold at1 Graded.Wide.literalValid Graded.Wide.Dynamic.legal
    simp only [pra_eval,right,oneE,Equations.proj,gE]
    exact Equations.nz _
  · rw [fullWordExact,predS]
    exact all j

theorem fullWordZero (x : X) : at2 fullWord Z x = Z := by
  change at2 (Rows.make fullDigit) Z x = Z
  rw [Rows.makeE]
  unfold Rows.complete
  rw [reverseMany,roll,runZ,sndPair]

/-- Actual original graph recoder descends in the new intrinsic marker
order. No receipt search, no WF premise, and no paid-history comparison. -/
theorem nativeDescends (x : X)
    (desc : ∀ n, at2 Graded.Wide.literal (at2 allGrades (S n) x) (at2 allGrades n x) = O) (n : X) :
    at2 (beforeCodePR interface 0) (at2 (actualMark fullDigit) (S (S (S n))) x)
      (at2 (actualMark fullDigit) (S (S n)) x) = O := by
  exact trajectoryDescends fullWord fullDigit x (fullWordZero x) (fun i => makeSnoc fullDigit i x)
    (fullLegal x desc) (S (S n))

/-- Exact numeric compiler output from an original launch program. -/
def sourceGraphSeatPR (launch : PR 1) : PR 2 := two allGrades (.proj 1) (one launch (.proj 0))
def sourceMarkPR (launch : PR 1) : PR 2 :=
  two (actualMark fullDigit) (inc (inc (.proj 1))) (one launch (.proj 0))

theorem sourceSeatAt (launch : PR 1) (p n : X) :
    at2 (sourceGraphSeatPR launch) p n = at2 allGrades n (at1 launch p) := by
  unfold at2 sourceGraphSeatPR
  rw [twoE,oneE,Equations.proj,Equations.proj]
  rfl

theorem sourceMarkAt (launch : PR 1) (p n : X) :
    at2 (sourceMarkPR launch) p n = at2 (actualMark fullDigit) (S (S n)) (at1 launch p) := by
  unfold at2 sourceMarkPR
  simp only [twoE,incE,oneE,Equations.proj]
  rfl

open Aperture.PRA.Object

def graphFormula (check launch : PR 1) : Fm :=
  .imp (.eq (.one check (.var 0)) (.succ .zero))
    (.eq (.two Graded.Wide.literal
      (.two (sourceGraphSeatPR launch) (.var 0) (.succ (.var 1)))
      (.two (sourceGraphSeatPR launch) (.var 0) (.var 1))) (.succ .zero))

def intrinsicFormula (check launch : PR 1) : Fm :=
  .imp (.eq (.one check (.var 0)) (.succ .zero))
    (.eq (.two (beforeCodePR interface 0)
      (.two (sourceMarkPR launch) (.var 0) (.succ (.var 1)))
      (.two (sourceMarkPR launch) (.var 0) (.var 1))) (.succ .zero))

/-- Literal empty-context object-PRA theorem transformer. In particular
it accepts the already established historical original Stock graph
formula with exactly the original launch and acceptance predicates. -/
theorem intrinsicObjectDescent (check launch : PR 1)
    (old : Derives plain [] (graphFormula check launch)) :
    Derives plain [] (intrinsicFormula check launch) := by
  apply Aperture.PRA.Object.complete
  intro M o m sat ν ass
  simp only [intrinsicFormula,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro ok
  change at2 (beforeCodePR interface 0) (at2 (sourceMarkPR launch) (ν 0) (S (ν 1)))
    (at2 (sourceMarkPR launch) (ν 0) (ν 1)) = O
  rw [sourceMarkAt,sourceMarkAt]
  apply nativeDescends
  intro n
  let env := extend (ν 0) (extend n (fun _ => Z))
  have h := sound old (M:=M) (fun _ a=>False.elim a) env (by intro q h; cases h)
  simp only [graphFormula,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val] at h
  change at1 check (ν 0) = O → at2 Graded.Wide.literal
    (at2 (sourceGraphSeatPR launch) (ν 0) (S n)) (at2 (sourceGraphSeatPR launch) (ν 0) n) = O at h
  have e := h ok
  rw [sourceSeatAt,sourceSeatAt] at e
  exact e


/-- Remove precisely the greatest universal-root class (code 2), leaving
both seed codes and every other valid/invalid numerical code. -/
def skipTopPR : PR 1 := ltIf (.proj 0) (constantPR 2) (.proj 0) (inc (.proj 0))
def rootlessCmpPR : PR 2 := two (beforeCodePR interface 0)
  (one skipTopPR (.proj 0)) (one skipTopPR (.proj 1))
def rootlessSourceMarkPR (launch : PR 1) : PR 2 := one pred (sourceMarkPR launch)

theorem markAbove (launch : PR 1) (p n : X) :
    S (S (S Z)) ≤ₚ at2 (sourceMarkPR launch) p n := by
  rw [sourceMarkAt,markAt]
  apply leSucc
  apply leSucc
  have wpos : at2 (trajectory fullDigit) (S (S n)) (at1 launch p) ≠ Z := by
    intro e
    rw [trajectoryS] at e
    have hh := congrArg width e
    rw [snocWidth,widthNil] at hh
    exact Equations.nz _ hh
  rw [← pos wpos]
  exact leSucc (leZ _)

theorem skipPredMark (launch : PR 1) (p n : X) :
    at1 skipTopPR (at2 (rootlessSourceMarkPR launch) p n) = at2 (sourceMarkPR launch) p n := by
  unfold at2 rootlessSourceMarkPR
  rw [oneE,predE]
  change at1 skipTopPR (P (at2 (sourceMarkPR launch) p n)) = _
  have hm := markAbove launch p n
  have nz : at2 (sourceMarkPR launch) p n ≠ Z := by
    intro e
    rw [e] at hm
    exact noSuccZ _ hm
  have lo : S (S Z) ≤ₚ P (at2 (sourceMarkPR launch) p n) := by
    apply lePred
    rw [pos nz]
    exact hm
  unfold at1 skipTopPR
  rw [Exec.lessE]
  simp only [constModel,Equations.proj,incE]
  change Exec.less (P (at2 (sourceMarkPR launch) p n)) (S (S Z)) _ (S (P (at2 (sourceMarkPR launch) p n))) = _
  rw [Exec.large lo,pos nz]
  rfl

def rootlessIntrinsicFormula (check launch : PR 1) : Fm :=
  .imp (.eq (.one check (.var 0)) (.succ .zero))
    (.eq (.two rootlessCmpPR
      (.two (rootlessSourceMarkPR launch) (.var 0) (.succ (.var 1)))
      (.two (rootlessSourceMarkPR launch) (.var 0) (.var 1))) (.succ .zero))

/-- Literal descent in the exact rootless comparison: original proof
stages are above the deleted empty-path class in every model. -/
theorem rootlessObjectDescent (check launch : PR 1)
    (old : Derives plain [] (graphFormula check launch)) :
    Derives plain [] (rootlessIntrinsicFormula check launch) := by
  apply Aperture.PRA.Object.complete
  intro M o m sat ν ass
  simp only [rootlessIntrinsicFormula,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro ok
  have h := sound (intrinsicObjectDescent check launch old) (M:=M) (fun _ a=>False.elim a) ν (by intro q h; cases h)
  simp only [intrinsicFormula,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val] at h
  change at1 check (ν 0) = O → at2 (beforeCodePR interface 0)
    (at2 (sourceMarkPR launch) (ν 0) (S (ν 1))) (at2 (sourceMarkPR launch) (ν 0) (ν 1)) = O at h
  change at2 rootlessCmpPR (at2 (rootlessSourceMarkPR launch) (ν 0) (S (ν 1)))
    (at2 (rootlessSourceMarkPR launch) (ν 0) (ν 1)) = O
  unfold at2 rootlessCmpPR
  rw [twoE,oneE,oneE,Equations.proj,Equations.proj]
  change at2 (beforeCodePR interface 0)
    (at1 skipTopPR (at2 (rootlessSourceMarkPR launch) (ν 0) (S (ν 1))))
    (at1 skipTopPR (at2 (rootlessSourceMarkPR launch) (ν 0) (ν 1))) = O
  rw [skipPredMark,skipPredMark]
  exact h ok


/-- Standard-model reindexing is a bijection onto all codes other than
exactly 2, with comparator pulled back literally. -/
theorem skipTopStandard (n : Nat) : Code.unary skipTopPR n = if n < 2 then n else n+1 := by
  unfold Code.unary skipTopPR
  simp only [runLt,constantExact,runInc,PR.eval,Bridge.cons,Fin.cases_zero]

theorem skipTopImage (n : Nat) : (∃ k, Code.unary skipTopPR k = n) ↔ n ≠ 2 := by
  constructor
  · rintro ⟨k,rfl⟩
    rw [skipTopStandard]
    split <;> omega
  · intro h
    by_cases lo : n < 2
    · exact ⟨n,by simp [skipTopStandard,lo]⟩
    · refine ⟨n-1,?_⟩
      rw [skipTopStandard]
      split <;> omega

theorem rootlessStandard (a b : Nat) : Bridge.test rootlessCmpPR a b =
    Bridge.test (beforeCodePR interface 0) (Code.unary skipTopPR a) (Code.unary skipTopPR b) := by
  unfold Bridge.test rootlessCmpPR
  rw [runTwo,runOne,runOne]
  rfl

#print axioms skipTopImage
#print axioms rootlessStandard
#print axioms rootlessObjectDescent
#print axioms intrinsicObjectDescent
#print axioms nativeDescends
#print axioms fullWordExact
#print axioms legalAll
end Aperture.MarkerAddress.Graph.Source
