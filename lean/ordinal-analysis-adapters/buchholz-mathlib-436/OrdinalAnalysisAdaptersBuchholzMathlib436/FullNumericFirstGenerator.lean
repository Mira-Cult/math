import OrdinalAnalysisAdaptersBuchholzMathlib436.FullNumericGenerators
set_option autoImplicit false
namespace ClassicalBuchholz.FullNumeric
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (uncode lookupEval code_uncode uncode_code code_injective code_arg_lt code_tail_lt pair_strict table tablePR tableEval tableLookup tableLookupExact table2 table2PR table2Eval table2LookupExact four eval4 three eval3 runFour runThree)

def F (i : Nat) : Raw→List Raw
  | .zero => []
  | .cons j a t => (if j=i then [a] else if tagLT i j then F i a else []) ++ F i t

theorem F_lift (i : Nat) (t : Raw) :
    (F i t).map liftTerm=Indexed.F (tag i) (liftTerm t) := by
  induction t with
  | zero => rfl
  | cons j a t ia it =>
    have he : tag j=tag i ↔ j=i := ⟨tag_injective,congrArg tag⟩
    by_cases h : j=i
    · simp [F,Indexed.F,liftTerm,h,it]
    · by_cases hl : tagLT i j <;> simp [F,Indexed.F,liftTerm,he,h,←tagLT_iff,hl,ia,it]

/-- First-occurrence generator scan, matching the distinct F_i
constructor rather than the all-descendants G_i constructor. -/
def firstGeneratorBody : PR 4 :=
  let n : PR 4 := .proj 0
  let w : PR 4 := .proj 1
  let i : PR 4 := .proj 2
  let u : PR 4 := .proj 3
  let j := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  let yes := inc (.zero : PR 4)
  let below := tableLookup n t w
  chooseZero n .zero
    (chooseZero below (eqIf j i (eqIf a u yes .zero)
      (tagIf i j (tableLookup n a w) .zero)) yes)

theorem firstGeneratorBodyEval (n w i u : Nat) :
    eval4 firstGeneratorBody n w i u =
      let j := (Aperture.Batch.decode (n-1)).1
      let a := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).1
      let t := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).2
      if n=0 then 0 else
      if ((unpack w)[n-1-t]?).getD 0=0 then
        if j=i then (if a=u then 1 else 0)
        else if tagLT i j then ((unpack w)[n-1-a]?).getD 0 else 0
      else 1 := by
  unfold eval4 firstGeneratorBody
  simp only [runChoose,runOne,runFirst,runSecond,runPred,tagIfRun,runEq,runInc,lookupEval]
  rfl

theorem firstGeneratorTableExact (i u n : Nat) :
    eval4 firstGeneratorBody n (pack (table2 firstGeneratorBody i u n)) i u =
      if uncode u∈F i (uncode n) then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    generalize ht : uncode n=t
    have hn : n=ParameterFreeReaders.Buchholz.code t := by rw [← ht,code_uncode]
    have hr : ∀ a : Term, ParameterFreeReaders.Buchholz.code a<n →
        ((table2 firstGeneratorBody i u n)[n-1-ParameterFreeReaders.Buchholz.code a]?).getD 0 =
          if uncode u∈F i a then 1 else 0 := by
      intro a ha
      rw [table2LookupExact _ _ _ _ _ ha,ih _ ha,uncode_code]
    rw [firstGeneratorBodyEval,unpack_pack,hn]
    cases t with
    | zero => simp [ParameterFreeReaders.Buchholz.code,F]
    | cons j a t =>
      have ha := code_arg_lt j a t
      have ht' := code_tail_lt j a t
      rw [← hn] at ha ht'
      have hA := hr a ha
      have hT := hr t ht'
      rw [hn] at hA hT
      simp only [ParameterFreeReaders.Buchholz.code,decoded,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false] at hA hT ⊢
      rw [hA,hT]
      by_cases htail : uncode u∈F i t
      · simp [htail,F]
      · by_cases hj : j=i
        · by_cases he : ParameterFreeReaders.Buchholz.code a=u
          · have e : uncode u=a := by rw [← he,uncode_code]
            simp [hj,he,F,e]
          · have e : uncode u≠a := by intro h; apply he; rw [← h,code_uncode]
            simp [htail,hj,he,F,e]
        · by_cases hj' : tagLT i j
          · simp [htail,hj,hj',F]
          · simp [htail,hj,hj',F]

def firstGeneratorPR : PR 3 :=
  let n : PR 3 := .proj 0
  let i : PR 3 := .proj 1
  let u : PR 3 := .proj 2
  four firstGeneratorBody n (three (table2PR firstGeneratorBody) n i u) i u

theorem firstGeneratorPRExact (i u n : Nat) :
    eval3 firstGeneratorPR n i u=if uncode u∈F i (uncode n) then 1 else 0 := by
  unfold eval3 firstGeneratorPR
  simp only [runFour,runThree]
  change eval4 firstGeneratorBody n (eval3 (table2PR firstGeneratorBody) n i u) i u=_
  rw [table2Eval,firstGeneratorTableExact]

#print axioms firstGeneratorPRExact

end ClassicalBuchholz.FullNumeric
