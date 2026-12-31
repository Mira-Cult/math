
import ParameterFreeReadersCoding.HistoryPR

namespace ParameterFreeReaders.Numeric
open Aperture.Bridge Aperture.KB

theorem run_append (op : Op) (c : Config) (u v : List Nat) :
    run op c (u++v)=(run op c u).bind (fun d => run op d v) := by
  induction u generalizing c with
  | nil => rfl
  | cons i u ih =>
    simp only [List.cons_append,run]
    cases next op c i <;> simp [ih]

theorem extension_strict (u v : List Nat) (h : v≠[]) : ParameterFreeReaders.KB (u++v) u := by
  induction u with
  | nil =>
    cases v with
    | nil => contradiction
    | cons => exact .extendRoot
  | cons i u ih => exact .same ih

theorem legalCode (op : Op) (t : Term) (w : List Nat)
    (h : History.Legal (LabelStep op) (.eval t [] .done) w) :
    decode op t (pack w) = some ⟨w,h⟩ := by
  change decodeLegal op t (unpack (pack w)) = _
  rw [unpack_pack]
  unfold decodeLegal
  simp [(valid_iff op _ _).mpr h]

/-- Each real appended transition strictly descends in the compiled
numerical history order, including private steps at index zero.
There is no restriction to draw-only or macro transitions. -/
theorem historyPR_step (p : PR 3) (t : Term) {w : List Nat} {c d : Config} {i : Nat}
    (h : run (dispatch p) (.eval t [] .done) w=some c)
    (h' : next (dispatch p) c i=some d) :
    test (historyPR p t) (pack (w++[i])) (pack w)=1 := by
  have hr : run (dispatch p) (.eval t [] .done) (w++[i])=some d := by
    rw [run_append,h]
    simp [run,h']
  have hw := (run_legal _ _ _).mp ⟨c,h⟩
  have hw' := (run_legal _ _ _).mp ⟨d,hr⟩
  apply (historyPRExact p t _ _).mpr
  simp only [compare,legalCode _ _ _ hw,legalCode _ _ _ hw',ParameterFreeReaders.KB.lt_iff]
  exact extension_strict w [i] (by simp)

#print axioms historyPR_step

end ParameterFreeReaders.Numeric


namespace ParameterFreeReaders.Numeric
open Aperture.Bridge Aperture.Code

/-- Padded history order with a new greatest element coded by zero;
all original history codes are shifted by one, as in Article 6 §6. -/
def topPR (p : PR 3) (t : Term) : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  chooseZero a .zero (chooseZero b (inc .zero)
    (two (historyPR p t) (one pred a) (one pred b)))

inductive WithTopRel (r : Nat → Nat → Prop) : Nat → Nat → Prop where
  | belowTop {n : Nat} : WithTopRel r (n+1) 0
  | old {n m : Nat} : r n m → WithTopRel r (n+1) (m+1)

theorem topPRExact (p : PR 3) (t : Term) (n m : Nat) :
    test (topPR p t) n m=1 ↔ WithTopRel (fun a b => test (historyPR p t) a b=1) n m := by
  unfold test topPR
  simp only [runChoose,runInc,runTwo,runOne,runPred]
  change (if n=0 then 0 else if m=0 then 1 else test (historyPR p t) (n-1) (m-1))=1 ↔ _
  cases n <;> cases m <;> simp
  · intro h; cases h
  · intro h; cases h
  · exact WithTopRel.belowTop
  · constructor
    · intro h; exact WithTopRel.old h
    · intro h; cases h with | old h => exact h

theorem withTopWF {r : Nat → Nat → Prop} (h : WellFounded r) :
    WellFounded (WithTopRel r) := by
  have oldAcc : ∀ n, Acc (WithTopRel r) (n+1) := by
    intro n
    induction n using h.induction with
    | h n ih =>
      apply Acc.intro
      intro m hm
      cases hm with | old hr => exact ih _ hr
  constructor
  intro n
  cases n with
  | zero =>
    apply Acc.intro
    intro m hm
    cases hm with | belowTop => exact oldAcc _
  | succ n => exact oldAcc n

theorem topPRWellFounded (p : PR 3) {t a} (h : Typed [] t a) :
    WellFounded (fun n m => test (topPR p t) n m=1) :=
  Subrelation.wf (fun h' => (topPRExact p t _ _).mp h') (withTopWF (historyPRWellFounded p h))

theorem positiveTopPRWellFounded (p : PR 3) {D t a}
    (bank : Acyclic D) (h : PositiveTyped D [] t a) :
    WellFounded (fun n m => test (topPR p t) n m=1) :=
  Subrelation.wf (fun h' => (topPRExact p t _ _).mp h')
    (withTopWF (positiveHistoryPRWellFounded p bank h))

#print axioms topPRExact
#print axioms topPRWellFounded
#print axioms positiveTopPRWellFounded

end ParameterFreeReaders.Numeric
