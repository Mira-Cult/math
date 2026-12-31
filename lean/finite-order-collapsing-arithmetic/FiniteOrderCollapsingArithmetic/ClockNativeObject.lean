import FiniteOrderCollapsingArithmetic.ClockNativeRawLegal

/-! Literal object-PRA transfer from the original physical-clock descent
formula.  The input theorem uses the unchanged numerical acceptance and
launch functions, and the output uses the raw collapse code itself. -/
namespace FiniteTrace.ClockNative.Raw.Source
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Rows Aperture.PRA.Exec Aperture.PRA.Object
open Aperture.Graded Aperture.Graded.PrimitiveDescent.Encoded
open Coding
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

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

/-- On an invalid parent, the original numerical comparator permits only
invalid children with strictly smaller numerical codes. -/
theorem badStep (v w : X)
    (h : at2 Aperture.Graded.Wide.literal v w = O)
    (bad : at1 Aperture.Graded.Wide.literalValid w = Z) :
    at1 Aperture.Graded.Wide.literalValid v = Z ∧ v <ₚ w := by
  unfold at2 Aperture.Graded.Wide.literal at h
  simp only [pra_eval,Aperture.PRA.push,Fin.cases_zero] at h
  rw [Exec.lessE] at h
  simp only [Equations.proj,incE,Equations.zero] at h
  have e : Fin.cases v (Aperture.PRA.push w Fin.elim0) (1 : Fin 2) = w := rfl
  rw [e] at h
  change cond (at1 Aperture.Graded.Wide.literalValid v)
    (cond (at1 Aperture.Graded.Wide.literalValid w) (Exec.less v w O Z) O)
    (cond (at1 Aperture.Graded.Wide.literalValid w) Z _) = O at h
  rw [bad,condZ,condZ] at h
  by_cases p : at1 Aperture.Graded.Wide.literalValid v = Z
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
    (desc : ∀ n, at2 Aperture.Graded.Wide.literal (at2 c (S n) x) (at2 c n x) = O) :
    ∀ n, at1 Aperture.Graded.Wide.literalValid (at2 c n x) ≠ Z := by
  intro n bad
  have h : ∀ i, at1 Aperture.Graded.Wide.literalValid (at2 c (n ⊕ₚ i) x) = Z ∧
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

def sourceGraphSeatPR (launch : PR 1) : PR 2 := two allGrades (.proj 1) (one launch (.proj 0))
theorem sourceSeatAt (launch : PR 1) (p n : X) :
    at2 (sourceGraphSeatPR launch) p n = at2 allGrades n (at1 launch p) := by
  unfold at2 sourceGraphSeatPR
  rw [twoE,oneE,Equations.proj,Equations.proj]
  rfl

def graphFormula (check launch : PR 1) : Fm :=
  .imp (.eq (.one check (.var 0)) (.succ .zero))
    (.eq (.two Aperture.Graded.Wide.literal
      (.two (sourceGraphSeatPR launch) (.var 0) (.succ (.var 1)))
      (.two (sourceGraphSeatPR launch) (.var 0) (.var 1))) (.succ .zero))


def sourceCollapsePR (launch : PR 1) : PR 2 := one markerCode (sourceGraphSeatPR launch)

theorem sourceCollapseAt (launch : PR 1) (p n : X) :
    at2 (sourceCollapsePR launch) p n = at1 markerCode (at2 allGrades n (at1 launch p)) := by
  unfold sourceCollapsePR
  rw [at2,oneE]
  exact congrArg (at1 markerCode) (sourceSeatAt launch p n)

def collapseFormula (check launch : PR 1) : Fm :=
  .imp (.eq (.one check (.var 0)) (.succ .zero))
    (.conj (.eq (.one legalCode (.two (sourceCollapsePR launch) (.var 0) (.var 1))) (.succ .zero))
      (.eq (.two strictCode
        (.two (sourceCollapsePR launch) (.var 0) (.succ (.var 1)))
        (.two (sourceCollapsePR launch) (.var 0) (.var 1))) (.succ .zero)))

theorem nativeCollapse (x n : X)
    (desc : ∀ n, at2 Aperture.Graded.Wide.literal (at2 allGrades (S n) x) (at2 allGrades n x) = O) :
    at1 legalCode (at1 markerCode (at2 allGrades n x)) = O ∧
    at2 strictCode (at1 markerCode (at2 allGrades (S n) x)) (at1 markerCode (at2 allGrades n x)) = O := by
  have h := legalAll allGrades x desc
  have hn := h n
  have hs := h (S n)
  rw [allAt] at hn hs ⊢
  rw [allAt]
  refine ⟨legal_marker _ _ _ hn,strict_marker _ _ _ _ hn hs ?_ ?_⟩
  · rw [oldWidth,oldWidth]
    exact leR _
  · intro i hi
    rw [oldWidth] at hi
    rw [oldSlot _ _ _ hi,oldSlot _ _ _ (leTrans hi (leStep _))]

theorem collapseObjectDescent (check launch : PR 1)
    (old : Derives plain [] (graphFormula check launch)) :
    Derives plain [] (collapseFormula check launch) := by
  apply Aperture.PRA.Object.complete
  intro M o m sat ν ass
  simp only [collapseFormula,Fm.conj,Tm.valZero,Fm.neg,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.val]
  intro ok
  intro impossible
  have hc :
      at1 legalCode (at2 (sourceCollapsePR launch) (ν 0) (ν 1)) = O ∧
        at2 strictCode (at2 (sourceCollapsePR launch) (ν 0) (S (ν 1)))
          (at2 (sourceCollapsePR launch) (ν 0) (ν 1)) = O := by
    rw [sourceCollapseAt,sourceCollapseAt]
    apply nativeCollapse
    intro n
    let env := extend (ν 0) (extend n (fun _ => Z))
    have h := sound old (M:=M) (fun _ a=>False.elim a) env (by intro q h; cases h)
    simp only [graphFormula,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val] at h
    change at1 check (ν 0) = O → at2 Aperture.Graded.Wide.literal
      (at2 (sourceGraphSeatPR launch) (ν 0) (S n)) (at2 (sourceGraphSeatPR launch) (ν 0) n) = O at h
    have e := h ok
    rw [sourceSeatAt,sourceSeatAt] at e
    exact e
  exact impossible hc.1 hc.2

#print axioms nativeCollapse
#print axioms collapseObjectDescent
end FiniteTrace.ClockNative.Raw.Source
