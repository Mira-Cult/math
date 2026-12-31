import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralNumericGenerators
set_option autoImplicit false




namespace ClassicalBuchholz.GeneralNumeric
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (code uncode lookupEval code_uncode uncode_code code_injective code_arg_lt code_tail_lt pair_strict table tablePR tableEval tableLookup tableLookupExact table2 table2PR table2Eval table2LookupExact four eval4 three eval3 runFour runThree)


noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p


def O (cmp : PR 2) (i : Nat) (a : Term) := ∀ u∈G cmp i a, before cmp u a=true
def headLE (cmp : PR 2) (i : Nat) (a : Term) : Term→Prop
  | .zero => True
  | .cons j b _ => tagLT cmp j i ∨ (j=i ∧ (before cmp b a=true ∨ b=a))
def Legal (cmp : PR 2) (valid : PR 1) : Term→Prop
  | .zero => True
  | .cons i a t => unary valid i=1 ∧ Legal cmp valid a ∧ Legal cmp valid t ∧ O cmp i a ∧ headLE cmp i a t

theorem generatorCheckExact (cmp : PR 2) (N t i : Nat) :
    eval3 (generatorCheck cmp) N t i =
      if ∀ u<N, uncode u∈(G cmp) i (uncode t) → before cmp (uncode u) (uncode t)=true then 1 else 0 := by
  classical
  induction N with
  | zero => change 1 = _; simp
  | succ N ih =>
    change (generatorCheckStep cmp).eval
      (cons (eval3 (generatorCheck cmp) N t i) (cons N (cons t (cons i Fin.elim0)))) = _
    simp only [generatorCheckStep,runChoose,runThree,runInc,runTwo]
    change (if eval3 (generatorCheck cmp) N t i=0 then 0
      else if eval3 (generatorPR cmp) t i N=0 then 1 else test (comparePR cmp) N t) = _
    rw [ih,generatorPRExact,comparePRExact]
    simp only [beforeCode]
    by_cases hall : ∀ u<N, uncode u∈(G cmp) i (uncode t) → before cmp (uncode u) (uncode t)=true
    · have eq : (∀ u<N+1, uncode u∈(G cmp) i (uncode t) → before cmp (uncode u) (uncode t)=true) ↔
          (uncode N∈(G cmp) i (uncode t) → before cmp (uncode N) (uncode t)=true) := by
        constructor
        · exact fun h => h N (by omega)
        · intro h u hu hmem
          by_cases he : u=N
          · subst u; exact h hmem
          · exact hall u (by omega) hmem
      rw [ite_eq_left hall]
      simp only [Nat.one_ne_zero,ite_false,eq]
      by_cases hmem : uncode N∈(G cmp) i (uncode t)
      · simp [hmem] ; rfl
      · simp [hmem]
    · have hnot : ¬ ∀ u<N+1, uncode u∈(G cmp) i (uncode t) → before cmp (uncode u) (uncode t)=true :=
        fun h => hall fun u hu => h u (by omega)
      rw [ite_eq_right hall,ite_eq_right hnot]
      rfl

theorem OPRExact (cmp : PR 2) (i n : Nat) : test (OPR cmp) i n = if (O cmp) i (uncode n) then 1 else 0 := by
  classical
  unfold test OPR
  simp only [runThree,runInc]
  change eval3 (generatorCheck cmp) (n+1) n i=_
  rw [generatorCheckExact]
  have eq : (∀ u<n+1, uncode u∈(G cmp) i (uncode n) → before cmp (uncode u) (uncode n)=true) ↔
      (O cmp) i (uncode n) := by
    constructor
    · intro h u hu
      have hb := code_G_lt cmp i (uncode n) hu
      rw [code_uncode] at hb
      simpa [uncode_code] using h (ParameterFreeReaders.Buchholz.code u) (by omega) (by simpa [uncode_code] using hu)
    · intro h u _ hu
      exact h _ hu
  by_cases h : (O cmp) i (uncode n)
  · rw [ite_eq_left h,ite_eq_left (eq.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (fun h' => h (eq.mp h'))]

theorem headPRRun (cmp : PR 2) (i a t : Nat) :
    eval3 (headPR cmp) i a t =
      let j := (Aperture.Batch.decode (t-1)).1
      let b := (Aperture.Batch.decode (Aperture.Batch.decode (t-1)).2).1
      if t=0 then 1 else if (tagLT cmp) j i then 1 else if i=j then
        if a=b then 1 else test (comparePR cmp) b a else 0 := by
  unfold eval3 headPR
  simp only [runChoose,runOne,runFirst,runSecond,runPred,tagIfRun,runEq,runInc,runTwo]
  rfl

theorem headPRExact (cmp : PR 2) (i a t : Nat) :
    eval3 (headPR cmp) i a t = if (headLE cmp) i (uncode a) (uncode t) then 1 else 0 := by
  classical
  generalize ha : uncode a=A
  generalize ht : uncode t=T
  have hA : a=ParameterFreeReaders.Buchholz.code A := by rw [← ha,code_uncode]
  have hT : t=ParameterFreeReaders.Buchholz.code T := by rw [← ht,code_uncode]
  rw [headPRRun,hA,hT]
  cases T with
  | zero => simp [ParameterFreeReaders.Buchholz.code,headLE]
  | cons j b u =>
    simp only [ParameterFreeReaders.Buchholz.code,decoded,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false,
      headLE,comparePRExact,beforeCode,uncode_code]
    by_cases hj : (tagLT cmp) j i
    · simp [hj]
    · by_cases he : i=j
      · subst j
        by_cases eq : A=b
        · subst b; simp [hj]
        · have hcode : ParameterFreeReaders.Buchholz.code A≠ParameterFreeReaders.Buchholz.code b := fun h => eq (code_injective h)
          have eq' : b≠A := Ne.symm eq
          simp [hj,hcode,eq']
      · simp [hj,he,Ne.symm he]

theorem legalBodyEval (cmp : PR 2) (valid : PR 1) (n w : Nat) :
    test (legalBody cmp valid) n w =
      let i := (Aperture.Batch.decode (n-1)).1
      let a := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).1
      let t := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).2
      if n=0 then 1 else
      if unary valid i=1 then
      if ((unpack w)[n-1-a]?).getD 0=0 then 0 else
      if ((unpack w)[n-1-t]?).getD 0=0 then 0 else
      if test (OPR cmp) i a=0 then 0 else eval3 (headPR cmp) i a t else 0 := by
  unfold test legalBody
  simp only [runChoose,runEq,runInc,lookupEval,runOne,runFirst,runSecond,runPred,runTwo,runThree]
  rfl

theorem legalTableExact (cmp : PR 2) (valid : PR 1) (n : Nat) :
    test (legalBody cmp valid) n (pack (table (legalBody cmp valid) n))=if (Legal cmp valid) (uncode n) then 1 else 0 := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    generalize ht : uncode n=t
    have hn : n=ParameterFreeReaders.Buchholz.code t := by rw [← ht,code_uncode]
    have hr : ∀ a : Term, ParameterFreeReaders.Buchholz.code a<n →
        ((table (legalBody cmp valid) n)[n-1-ParameterFreeReaders.Buchholz.code a]?).getD 0 =
          if (Legal cmp valid) a then 1 else 0 := by
      intro a ha
      rw [tableLookupExact _ _ _ ha,ih _ ha,uncode_code]
    rw [legalBodyEval,unpack_pack,hn]
    cases t with
    | zero => simp [ParameterFreeReaders.Buchholz.code,Legal]
    | cons i a t =>
      have ha := code_arg_lt i a t
      have ht' := code_tail_lt i a t
      rw [← hn] at ha ht'
      have hA := hr a ha
      have hT := hr t ht'
      rw [hn] at hA hT
      simp only [ParameterFreeReaders.Buchholz.code,decoded,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false] at hA hT ⊢
      rw [hA,hT,OPRExact,headPRExact,uncode_code,uncode_code]
      by_cases hv : unary valid i=1 <;> by_cases ha' : (Legal cmp valid) a <;> by_cases ht'' : (Legal cmp valid) t <;>
        by_cases ho : (O cmp) i a <;> by_cases hh : (headLE cmp) i a t <;>
          simp [Legal,hv,ha',ht'',ho,hh]

theorem legalPRExact (cmp : PR 2) (valid : PR 1) (n : Nat) : unary (legalPR cmp valid) n=1 ↔ (Legal cmp valid) (uncode n) := by
  classical
  unfold unary legalPR
  simp only [runTwo,runOne]
  change test (legalBody cmp valid) n (unary (tablePR (legalBody cmp valid)) n)=1 ↔ _
  rw [tableEval,legalTableExact]
  by_cases h : (Legal cmp valid) (uncode n) <;> simp [h]


#print axioms OPRExact
#print axioms legalPRExact
end ClassicalBuchholz.GeneralNumeric
