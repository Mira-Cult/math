import OrdinalAnalysisAdaptersBuchholzMathlib436.FullNumericCompare
import OrdinalAnalysisAdaptersBuchholzMathlib436.FullNumericGenerators




namespace ClassicalBuchholz.FullNumeric
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (code uncode lookupEval code_uncode uncode_code code_injective code_arg_lt code_tail_lt pair_strict table tablePR tableEval tableLookup tableLookupExact table2 table2PR table2Eval table2LookupExact four eval4 three eval3 runFour runThree)


noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

def generatorCheckStep : PR 4 :=
  let acc : PR 4 := .proj 0
  let u : PR 4 := .proj 1
  let t : PR 4 := .proj 2
  let i : PR 4 := .proj 3
  chooseZero acc .zero
    (chooseZero (three generatorPR t i u) (inc .zero) (two comparePR u t))

def generatorCheck : PR 3 := .recN (inc .zero) generatorCheckStep

theorem generatorCheckExact (N t i : Nat) :
    eval3 generatorCheck N t i =
      if ∀ u<N, uncode u∈G i (uncode t) → LT (uncode u) (uncode t) then 1 else 0 := by
  classical
  induction N with
  | zero => change 1 = _; simp
  | succ N ih =>
    change generatorCheckStep.eval
      (cons (eval3 generatorCheck N t i) (cons N (cons t (cons i Fin.elim0)))) = _
    simp only [generatorCheckStep,runChoose,runThree,runInc,runTwo]
    change (if eval3 generatorCheck N t i=0 then 0
      else if eval3 generatorPR t i N=0 then 1 else test comparePR N t) = _
    rw [ih,generatorPRExact,comparePRExact]
    simp only [show beforeCode N t = true ↔ LT (uncode N) (uncode t) from before_iff _ _]
    by_cases hall : ∀ u<N, uncode u∈G i (uncode t) → LT (uncode u) (uncode t)
    · have eq : (∀ u<N+1, uncode u∈G i (uncode t) → LT (uncode u) (uncode t)) ↔
          (uncode N∈G i (uncode t) → LT (uncode N) (uncode t)) := by
        constructor
        · exact fun h => h N (by omega)
        · intro h u hu hmem
          by_cases he : u=N
          · subst u; exact h hmem
          · exact hall u (by omega) hmem
      rw [ite_eq_left hall]
      simp only [Nat.one_ne_zero,ite_false,eq]
      by_cases hmem : uncode N∈G i (uncode t)
      · simp [hmem]
      · simp [hmem]
    · have hnot : ¬ ∀ u<N+1, uncode u∈G i (uncode t) → LT (uncode u) (uncode t) :=
        fun h => hall fun u hu => h u (by omega)
      rw [ite_eq_right hall,ite_eq_right hnot]
      rfl

def OPR : PR 2 := three generatorCheck (inc (.proj 1)) (.proj 1) (.proj 0)

theorem OPRExact (i n : Nat) : test OPR i n = if O i (uncode n) then 1 else 0 := by
  classical
  unfold test OPR
  simp only [runThree,runInc]
  change eval3 generatorCheck (n+1) n i=_
  rw [generatorCheckExact]
  have eq : (∀ u<n+1, uncode u∈G i (uncode n) → LT (uncode u) (uncode n)) ↔
      O i (uncode n) := by
    constructor
    · intro h u hu
      have hb := code_G_lt i (uncode n) hu
      rw [code_uncode] at hb
      simpa [uncode_code] using h (ParameterFreeReaders.Buchholz.code u) (by omega) (by simpa [uncode_code] using hu)
    · intro h u _ hu
      exact h _ hu
  by_cases h : O i (uncode n)
  · rw [ite_eq_left h,ite_eq_left (eq.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (fun h' => h (eq.mp h'))]

def headPR : PR 3 :=
  let i : PR 3 := .proj 0
  let a : PR 3 := .proj 1
  let t : PR 3 := .proj 2
  let j := one first (one pred t)
  let b := one first (one second (one pred t))
  let yes := inc (.zero : PR 3)
  chooseZero t yes (tagIf j i yes (eqIf i j (eqIf a b yes (two comparePR b a)) .zero))

theorem headPRRun (i a t : Nat) :
    eval3 headPR i a t =
      let j := (Aperture.Batch.decode (t-1)).1
      let b := (Aperture.Batch.decode (Aperture.Batch.decode (t-1)).2).1
      if t=0 then 1 else if tagLT j i then 1 else if i=j then
        if a=b then 1 else test comparePR b a else 0 := by
  unfold eval3 headPR
  simp only [runChoose,runOne,runFirst,runSecond,runPred,tagIfRun,runEq,runInc,runTwo]
  rfl

theorem headPRExact (i a t : Nat) :
    eval3 headPR i a t = if headLE i (uncode a) (uncode t) then 1 else 0 := by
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
    by_cases hj : tagLT j i
    · simp [hj]
    · by_cases he : i=j
      · subst j
        by_cases eq : A=b
        · subst b; simp [hj]
        · have hcode : ParameterFreeReaders.Buchholz.code A≠ParameterFreeReaders.Buchholz.code b := fun h => eq (code_injective h)
          have eq' : b≠A := Ne.symm eq
          simp [hj,hcode,eq',before_iff]
      · simp [hj,he,Ne.symm he]

def legalBody : PR 2 :=
  let n : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  let i := one first (one pred n)
  let a := one first (one second (one pred n))
  let t := one second (one second (one pred n))
  chooseZero n (inc .zero)
    (chooseZero (tableLookup n a w) .zero
      (chooseZero (tableLookup n t w) .zero
        (chooseZero (two OPR i a) .zero (three headPR i a t))))

theorem legalBodyEval (n w : Nat) :
    test legalBody n w =
      let i := (Aperture.Batch.decode (n-1)).1
      let a := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).1
      let t := (Aperture.Batch.decode (Aperture.Batch.decode (n-1)).2).2
      if n=0 then 1 else
      if ((unpack w)[n-1-a]?).getD 0=0 then 0 else
      if ((unpack w)[n-1-t]?).getD 0=0 then 0 else
      if test OPR i a=0 then 0 else eval3 headPR i a t := by
  unfold test legalBody
  simp only [runChoose,runInc,lookupEval,runOne,runFirst,runSecond,runPred,runTwo,runThree]
  rfl

theorem legalTableExact (n : Nat) :
    test legalBody n (pack (table legalBody n))=if Legal (uncode n) then 1 else 0 := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    generalize ht : uncode n=t
    have hn : n=ParameterFreeReaders.Buchholz.code t := by rw [← ht,code_uncode]
    have hr : ∀ a : Term, ParameterFreeReaders.Buchholz.code a<n →
        ((table legalBody n)[n-1-ParameterFreeReaders.Buchholz.code a]?).getD 0 =
          if Legal a then 1 else 0 := by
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
      by_cases ha' : Legal a <;> by_cases ht'' : Legal t <;>
        by_cases ho : O i a <;> by_cases hh : headLE i a t <;>
          simp [Legal,ha',ht'',ho,hh]

def legalPR : PR 1 := two legalBody (.proj 0) (one (tablePR legalBody) (.proj 0))

theorem legalPRExact (n : Nat) : unary legalPR n=1 ↔ Legal (uncode n) := by
  classical
  unfold unary legalPR
  simp only [runTwo,runOne]
  change test legalBody n (unary (tablePR legalBody) n)=1 ↔ _
  rw [tableEval,legalTableExact]
  by_cases h : Legal (uncode n) <;> simp [h]

#print axioms OPRExact
#print axioms headPRExact
#print axioms legalPRExact

end ClassicalBuchholz.FullNumeric
