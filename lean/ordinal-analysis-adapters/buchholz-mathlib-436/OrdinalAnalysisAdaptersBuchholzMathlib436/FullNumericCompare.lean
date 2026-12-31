import OrdinalAnalysisAdaptersBuchholzMathlib436.FullNumericSyntax




namespace ClassicalBuchholz.FullNumeric
open ClassicalBuchholz
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (code uncode lookupEval code_uncode uncode_code code_injective code_arg_lt code_tail_lt pair_strict table tablePR tableEval tableLookup tableLookupExact table2 table2PR table2Eval table2LookupExact four eval4 three eval3 runFour runThree)


def compareBody : PR 2 :=
  let n : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  let a := one first n
  let b := one second n
  let a' := one pred a
  let b' := one pred b
  let i := one first a'
  let j := one first b'
  let x := one first (one second a')
  let y := one first (one second b')
  let t := one second (one second a')
  let u := one second (one second b')
  let yes := inc (.zero : PR 2)
  chooseZero a (chooseZero b .zero yes)
    (chooseZero b .zero
      (tagIf i j yes
        (eqIf i j (eqIf x y (tableLookup n (pair t u) w)
          (tableLookup n (pair x y) w)) .zero)))

def beforeCode (t u : Nat) : Bool := before (uncode t) (uncode u)

theorem compareBodyEval (n w : Nat) :
    test compareBody n w =
      let a := (Aperture.Batch.decode n).1
      let b := (Aperture.Batch.decode n).2
      let a' := Aperture.Batch.decode (a-1)
      let b' := Aperture.Batch.decode (b-1)
      let x := Aperture.Batch.decode a'.2
      let y := Aperture.Batch.decode b'.2
      if a=0 then (if b=0 then 0 else 1)
      else if b=0 then 0
      else if tagLT a'.1 b'.1 then 1
      else if a'.1=b'.1 then
        if x.1=y.1 then ((unpack w)[n-1-encode x.2 y.2]?).getD 0
        else ((unpack w)[n-1-encode x.1 y.1]?).getD 0
      else 0 := by
  unfold test compareBody
  simp only [runChoose,runOne,runFirst,runSecond,runPred,tagIfRun,runEq,runInc,
    lookupEval,runPair]
  rfl

theorem compareTableExact (n : Nat) :
    test compareBody n (pack (table compareBody n)) =
      if beforeCode (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2 then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold beforeCode
    generalize ht : uncode (Aperture.Batch.decode n).1=t
    generalize hu : uncode (Aperture.Batch.decode n).2=u
    have hn : n=encode (ParameterFreeReaders.Buchholz.code t) (ParameterFreeReaders.Buchholz.code u) := by rw [← ht,← hu,code_uncode,code_uncode,encoded]
    have hr : ∀ a b : Term, encode (ParameterFreeReaders.Buchholz.code a) (ParameterFreeReaders.Buchholz.code b)<n →
        ((table compareBody n)[n-1-encode (ParameterFreeReaders.Buchholz.code a) (ParameterFreeReaders.Buchholz.code b)]?).getD 0 =
          if before a b then 1 else 0 := by
      intro a b hab
      rw [tableLookupExact _ _ _ hab,ih _ hab]
      simp [beforeCode,decoded,uncode_code]
    rw [compareBodyEval,unpack_pack,hn]
    cases t with
    | zero => cases u <;> simp [ParameterFreeReaders.Buchholz.code,before,liftTerm,Indexed.before,decoded]
    | cons i a t =>
      cases u with
      | zero => simp [ParameterFreeReaders.Buchholz.code,before,liftTerm,Indexed.before,decoded]
      | cons j b u =>
        have hArgs := pair_strict (code_arg_lt i a t) (code_arg_lt j b u)
        have hTail := pair_strict (code_tail_lt i a t) (code_tail_lt j b u)
        rw [← hn] at hArgs hTail
        have hA := hr a b hArgs
        have hT := hr t u hTail
        rw [hn] at hA hT
        simp only [ParameterFreeReaders.Buchholz.code,decoded,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false] at hA hT ⊢
        rw [hA,hT]
        by_cases hlt : tagLT i j
        · simp [hlt,before_cons]
        · by_cases he : i=j
          · subst j
            by_cases eq : a=b
            · subst b
              have hfalse : before a a=false := by
                cases h : before a a
                · rfl
                · exact False.elim (irrefl a ((before_iff _ _).mp h))
              simp [before_cons,hfalse,tagLT]
            · have hc : ParameterFreeReaders.Buchholz.code a≠ParameterFreeReaders.Buchholz.code b := fun h => eq (code_injective h)
              cases h : before a b <;> simp [before_cons,h,eq,hc,tagLT]
          · simp [before_cons,hlt,he]

def comparePR : PR 2 :=
  let n := pair (.proj 0 : PR 2) (.proj 1)
  two compareBody n (one (tablePR compareBody) n)

theorem comparePRExact (a b : Nat) :
    test comparePR a b = if beforeCode a b then 1 else 0 := by
  unfold test comparePR
  simp only [runTwo,runOne,runPair]
  change test compareBody (encode a b) (unary (tablePR compareBody) (encode a b))=_
  rw [tableEval,compareTableExact,decoded]

theorem comparePRTerm (t u : Term) : test comparePR (ParameterFreeReaders.Buchholz.code t) (ParameterFreeReaders.Buchholz.code u)=1 ↔ LT t u := by
  rw [comparePRExact]
  simp only [beforeCode,uncode_code]
  rw [← before_iff]
  cases before t u <;> simp

#print axioms compareTableExact
#print axioms comparePRExact
#print axioms comparePRTerm

end ClassicalBuchholz.FullNumeric
