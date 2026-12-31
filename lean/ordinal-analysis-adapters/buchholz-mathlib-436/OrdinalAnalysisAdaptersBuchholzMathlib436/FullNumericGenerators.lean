import OrdinalAnalysisAdaptersBuchholzMathlib436.FullNumericCompare

namespace ClassicalBuchholz.FullNumeric
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (code uncode lookupEval code_uncode uncode_code code_injective code_arg_lt code_tail_lt pair_strict table tablePR tableEval tableLookup tableLookupExact table2 table2PR table2Eval table2LookupExact four eval4 three eval3 runFour runThree)
theorem code_G_lt (i : Nat) (t : Term) {u : Term} (h : u∈G i t) :
    ParameterFreeReaders.Buchholz.code u<ParameterFreeReaders.Buchholz.code t := by
  induction t with
  | zero => simp [G] at h
  | cons j a t ia it =>
    simp only [G,List.mem_append] at h
    rcases h with h|h
    · by_cases hj : tagLT j i
      · simp [hj] at h
      · simp [hj] at h
        rcases h with h|h
        · subst u; exact code_arg_lt j a t
        · exact Nat.lt_trans (ia h) (code_arg_lt j a t)
    · exact Nat.lt_trans (it h) (code_tail_lt j a t)

/-- G_i generator membership by a parameterized course-of-values
table. Parameters are the threshold i and candidate generator ParameterFreeReaders.Buchholz.code. -/
def generatorBody : PR 4 :=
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
    (chooseZero below (tagIf j i .zero (eqIf a u yes (tableLookup n a w))) yes)

theorem generatorBodyEval (n w i u : Nat) :
    eval4 generatorBody n w i u =
      let j := (Aperture.Batch.decode (n-1)).1
      let a := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).1
      let t := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).2
      if n=0 then 0 else
      if ((unpack w)[n-1-t]?).getD 0=0 then
        if tagLT j i then 0 else if a=u then 1 else ((unpack w)[n-1-a]?).getD 0
      else 1 := by
  unfold eval4 generatorBody
  simp only [runChoose,runOne,runFirst,runSecond,runPred,tagIfRun,runEq,runInc,lookupEval]
  rfl

theorem generatorTableExact (i u n : Nat) :
    eval4 generatorBody n (pack (table2 generatorBody i u n)) i u =
      if uncode u∈G i (uncode n) then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    generalize ht : uncode n=t
    have hn : n=ParameterFreeReaders.Buchholz.code t := by rw [← ht,code_uncode]
    have hr : ∀ a : Term, ParameterFreeReaders.Buchholz.code a<n →
        ((table2 generatorBody i u n)[n-1-ParameterFreeReaders.Buchholz.code a]?).getD 0 =
          if uncode u∈G i a then 1 else 0 := by
      intro a ha
      rw [table2LookupExact _ _ _ _ _ ha,ih _ ha,uncode_code]
    rw [generatorBodyEval,unpack_pack,hn]
    cases t with
    | zero => simp [ParameterFreeReaders.Buchholz.code,G]
    | cons j a t =>
      have ha := code_arg_lt j a t
      have ht' := code_tail_lt j a t
      rw [← hn] at ha ht'
      have hA := hr a ha
      have hT := hr t ht'
      rw [hn] at hA hT
      simp only [ParameterFreeReaders.Buchholz.code,decoded,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false] at hA hT ⊢
      rw [hA,hT]
      by_cases htail : uncode u∈G i t
      · simp [htail,G]
      · by_cases hj : tagLT j i
        · simp [htail,hj,G]
        · by_cases he : ParameterFreeReaders.Buchholz.code a=u
          · have e : uncode u=a := by rw [← he,uncode_code]
            simp [hj,he,G,e]
          · have e : uncode u≠a := by intro h; apply he; rw [← h,code_uncode]
            cases h : decide (uncode u∈G i a) <;> simp [htail,hj,he,G,e]

def generatorPR : PR 3 :=
  let n : PR 3 := .proj 0
  let i : PR 3 := .proj 1
  let u : PR 3 := .proj 2
  four generatorBody n (three (table2PR generatorBody) n i u) i u

theorem generatorPRExact (i u n : Nat) :
    eval3 generatorPR n i u=if uncode u∈G i (uncode n) then 1 else 0 := by
  unfold eval3 generatorPR
  simp only [runFour,runThree]
  change eval4 generatorBody n (eval3 (table2PR generatorBody) n i u) i u=_
  rw [table2Eval,generatorTableExact]


#print axioms generatorPRExact
end ClassicalBuchholz.FullNumeric
