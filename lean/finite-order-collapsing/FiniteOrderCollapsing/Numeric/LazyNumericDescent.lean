import FiniteOrderCollapsing.Numeric.LazyMarkerNumeric
import FiniteOrderCollapsing.Lazy.LazyAlignment
import FiniteOrderCollapsing.Numeric.LazyPRCompare
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open LazyMajorant LazyPRCompare
theorem tagsNoAncestor {c : CostD} {p q : Prefix} {r s : Receipt} {tail : List Nat}
    (hp : check c p r=true) (hq : check c q s=true)
    (he : pathTags q=pathTags p++tail) : tail=[] := by
  induction p generalizing c q with
  | nil =>
    cases q with
    | nil => simpa [pathTags] using he.symm
    | cons a q =>
      rcases a with ⟨i,r'⟩
      have h := leafNoChild hp i r'
      simp [check,h] at hq
  | cons a p ih =>
    rcases a with ⟨i,r'⟩
    cases q with
    | nil => simp [pathTags] at he
    | cons b q =>
      rcases b with ⟨j,s'⟩
      simp only [pathTags,List.map_cons,List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      cases h1 : next c j r' with
      | none => simp [check,h1] at hp
      | some d =>
        cases h2 : next c j s' with
        | none => simp [check,h2] at hq
        | some e =>
          obtain ⟨_,rfl⟩ := nextUnique h1 h2
          exact ih (by simpa [check,h1] using hp) (by simpa [check,h2] using hq) he

theorem strictOfLt (p q : List Nat) (h : StructuralMajorant.pathCmp p q=.lt)
    (hn : ∀ tail, q=p++tail → tail=[]) : strictPrefix p q=true := by
  induction p generalizing q with
  | nil =>
    have e := hn q (by simp)
    subst q
    simp [StructuralMajorant.pathCmp] at h
  | cons a p ih =>
    cases q with
    | nil => simp [StructuralMajorant.pathCmp] at h
    | cons b q =>
      rcases Nat.lt_trichotomy a b with hh|hh|hh
      · simp [strictPrefix,hh]
      · subst b
        simp [StructuralMajorant.pathCmp] at h
        simp only [strictPrefix,Nat.lt_irrefl,ite_false,ite_true]
        exact ih q h (fun tail e => hn tail (by simp [e]))
      · simp [StructuralMajorant.pathCmp,Nat.compare_eq_gt.mpr hh] at h

theorem numericStepDescent {e : Aperture.Pure.S} (closed : StructuralMajorant.width (StructuralMajorant.emit e)=0)
    {s t : Shadow} {n : Nat} (hr : Trace e s) (hs : sourceStep n s=some t) :
    test belowPR (unary literalTagsPR (shadowCode t)) (unary literalTagsPR (shadowCode s))=1 := by
  obtain ⟨h₁,h₂,h₃⟩ := traceDescent closed hr hs
  rw [literalTagsParity,literalTagsParity,belowPRCorrect]
  have h := strictOfLt _ _ h₃ (fun tail he => tagsNoAncestor h₂ h₁ he)
  change strictPrefix (pathTags (marker t).1) (pathTags (marker s).1)=true at h
  simp [h]

def descentMonitorPR : PR 3 :=
  let cur := two replyPrefixPR (.proj 0) (.proj 1)
  let nxt := two shadowStepPR (.proj 2) (one pred cur)
  chooseZero cur (numPR 1) (chooseZero nxt (numPR 1)
    (two belowPR (one literalTagsPR (one pred nxt)) (one literalTagsPR (one pred cur))))

theorem monitorEquation (a b n : Nat) :
    descentMonitorPR.eval (cons a (cons b (cons n Fin.elim0))) =
    let cur := test replyPrefixPR a b
    let nxt := test shadowStepPR n (cur-1)
    if cur=0 then 1 else if nxt=0 then 1
      else test belowPR (unary literalTagsPR (nxt-1)) (unary literalTagsPR (cur-1)) := by
  simp [descentMonitorPR,runChoose,runTwo,runOne,runPred,numPRRun,PR.eval,cons]
  rfl

theorem monitorCorrect (e : Aperture.Pure.S)
    (closed : StructuralMajorant.width (StructuralMajorant.emit e)=0) (rs : Word) (n : Nat) :
    descentMonitorPR.eval (cons (exprCode (StructuralMajorant.emit e)) (cons (pack rs) (cons n Fin.elim0))) = 1 := by
  rw [monitorEquation]
  dsimp only
  rw [replyPrefixParity]
  cases hs : runReplies rs (some (Shadow.start e)) with
  | none => rfl
  | some s =>
    have hr : Trace e s := replyTrace .start hs
    have hcode : shadowOption (some s)=shadowCode s+1 := rfl
    rw [hcode]
    simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
    rw [shadowStepParity]
    cases ht : sourceStep n s with
    | none => rfl
    | some t =>
      have htcode : shadowOption (some t)=shadowCode t+1 := rfl
      rw [htcode]
      simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
      exact numericStepDescent closed hr ht

#print axioms numericStepDescent
#print axioms monitorCorrect
end FiniteTrace.LazyNumeric
