import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralNumericCompare
set_option autoImplicit false

namespace ClassicalBuchholz.GeneralNumeric
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (code uncode lookupEval code_uncode uncode_code code_injective code_arg_lt code_tail_lt pair_strict table tablePR tableEval tableLookup tableLookupExact table2 table2PR table2Eval table2LookupExact four eval4 three eval3 runFour runThree)

def G (cmp : PR 2) (i : Nat) : Term → List Term
  | .zero => []
  | .cons j a t => (if tagLT cmp j i then [] else a::G cmp i a) ++ G cmp i t

def F (cmp : PR 2) (i : Nat) : Term → List Term
  | .zero => []
  | .cons j a t => (if j=i then [a] else if tagLT cmp i j then F cmp i a else []) ++ F cmp i t

theorem code_G_lt (cmp : PR 2) (i : Nat) (t : Term) {u : Term} (h : u∈(G cmp) i t) :
    ParameterFreeReaders.Buchholz.code u<ParameterFreeReaders.Buchholz.code t := by
  induction t with
  | zero => simp [G] at h
  | cons j a t ia it =>
    simp only [G,List.mem_append] at h
    rcases h with h|h
    · by_cases hj : (tagLT cmp) j i
      · simp [hj] at h
      · simp [hj] at h
        rcases h with h|h
        · subst u; exact code_arg_lt j a t
        · exact Nat.lt_trans (ia h) (code_arg_lt j a t)
    · exact Nat.lt_trans (it h) (code_tail_lt j a t)

theorem generatorBodyEval (cmp : PR 2) (n w i u : Nat) :
    eval4 (generatorBody cmp) n w i u =
      let j := (Aperture.Batch.decode (n-1)).1
      let a := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).1
      let t := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).2
      if n=0 then 0 else
      if ((unpack w)[n-1-t]?).getD 0=0 then
        if (tagLT cmp) j i then 0 else if a=u then 1 else ((unpack w)[n-1-a]?).getD 0
      else 1 := by
  unfold eval4 generatorBody
  simp only [runChoose,runOne,runFirst,runSecond,runPred,tagIfRun,runEq,runInc,lookupEval]
  rfl

theorem generatorTableExact (cmp : PR 2) (i u n : Nat) :
    eval4 (generatorBody cmp) n (pack (table2 (generatorBody cmp) i u n)) i u =
      if uncode u∈(G cmp) i (uncode n) then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    generalize ht : uncode n=t
    have hn : n=ParameterFreeReaders.Buchholz.code t := by rw [← ht,code_uncode]
    have hr : ∀ a : Term, ParameterFreeReaders.Buchholz.code a<n →
        ((table2 (generatorBody cmp) i u n)[n-1-ParameterFreeReaders.Buchholz.code a]?).getD 0 =
          if uncode u∈(G cmp) i a then 1 else 0 := by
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
      by_cases htail : uncode u∈(G cmp) i t
      · simp [htail,G]
      · by_cases hj : (tagLT cmp) j i
        · simp [htail,hj,G]
        · by_cases he : ParameterFreeReaders.Buchholz.code a=u
          · have e : uncode u=a := by rw [← he,uncode_code]
            simp [hj,he,G,e]
          · have e : uncode u≠a := by intro h; apply he; rw [← h,code_uncode]
            cases h : decide (uncode u∈(G cmp) i a) <;> simp [htail,hj,he,G,e]

theorem generatorPRExact (cmp : PR 2) (i u n : Nat) :
    eval3 (generatorPR cmp) n i u=if uncode u∈(G cmp) i (uncode n) then 1 else 0 := by
  unfold eval3 generatorPR
  simp only [runFour,runThree]
  change eval4 (generatorBody cmp) n (eval3 (table2PR (generatorBody cmp)) n i u) i u=_
  rw [table2Eval,generatorTableExact]


theorem firstGeneratorBodyEval (cmp : PR 2) (n w i u : Nat) :
    eval4 (firstGeneratorBody cmp) n w i u =
      let j := (Aperture.Batch.decode (n-1)).1
      let a := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).1
      let t := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).2
      if n=0 then 0 else
      if ((unpack w)[n-1-t]?).getD 0=0 then
        if j=i then (if a=u then 1 else 0)
        else if (tagLT cmp) i j then ((unpack w)[n-1-a]?).getD 0 else 0
      else 1 := by
  unfold eval4 firstGeneratorBody
  simp only [runChoose,runOne,runFirst,runSecond,runPred,tagIfRun,runEq,runInc,lookupEval]
  rfl

theorem firstGeneratorTableExact (cmp : PR 2) (i u n : Nat) :
    eval4 (firstGeneratorBody cmp) n (pack (table2 (firstGeneratorBody cmp) i u n)) i u =
      if uncode u∈(F cmp) i (uncode n) then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    generalize ht : uncode n=t
    have hn : n=ParameterFreeReaders.Buchholz.code t := by rw [← ht,code_uncode]
    have hr : ∀ a : Term, ParameterFreeReaders.Buchholz.code a<n →
        ((table2 (firstGeneratorBody cmp) i u n)[n-1-ParameterFreeReaders.Buchholz.code a]?).getD 0 =
          if uncode u∈(F cmp) i a then 1 else 0 := by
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
      by_cases htail : uncode u∈(F cmp) i t
      · simp [htail,F]
      · by_cases hj : j=i
        · by_cases he : ParameterFreeReaders.Buchholz.code a=u
          · have e : uncode u=a := by rw [← he,uncode_code]
            simp [hj,he,F,e]
          · have e : uncode u≠a := by intro h; apply he; rw [← h,code_uncode]
            simp [htail,hj,he,F,e]
        · by_cases hj' : (tagLT cmp) i j
          · simp [htail,hj,hj',F]
          · simp [htail,hj,hj',F]

theorem firstGeneratorPRExact (cmp : PR 2) (i u n : Nat) :
    eval3 (firstGeneratorPR cmp) n i u=if uncode u∈(F cmp) i (uncode n) then 1 else 0 := by
  unfold eval3 firstGeneratorPR
  simp only [runFour,runThree]
  change eval4 (firstGeneratorBody cmp) n (eval3 (table2PR (firstGeneratorBody cmp)) n i u) i u=_
  rw [table2Eval,firstGeneratorTableExact]


#print axioms generatorPRExact
#print axioms firstGeneratorPRExact
end ClassicalBuchholz.GeneralNumeric
