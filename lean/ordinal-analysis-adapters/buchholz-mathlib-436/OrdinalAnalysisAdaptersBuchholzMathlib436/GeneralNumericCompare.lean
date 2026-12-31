import OrdinalAnalysisAdaptersBuchholzMathlib436.GeneralNumericDefs
set_option autoImplicit false
namespace ClassicalBuchholz.GeneralNumeric
open Aperture.Batch Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz (code uncode lookupEval code_uncode uncode_code code_injective code_arg_lt code_tail_lt pair_strict table tablePR tableEval tableLookup tableLookupExact table2 table2PR table2Eval table2LookupExact four eval4 three eval3 runFour runThree)
abbrev Term := ParameterFreeReaders.Buchholz.Term
def tagLT (cmp : PR 2) (i j : Nat) : Prop := test cmp i j=1
instance (cmp : PR 2) (i j : Nat) : Decidable (tagLT cmp i j) := inferInstanceAs (Decidable (test cmp i j=1))

def before (cmp : PR 2) : Term→Term→Bool
  | .zero,.zero => false
  | .zero,.cons .. => true
  | .cons ..,.zero => false
  | .cons i a t,.cons j b u =>
    if tagLT cmp i j then true else if i=j then
      if a=b then before cmp t u else before cmp a b
    else false
termination_by a b=>sizeOf a+sizeOf b

theorem tagIfRun {n : Nat} (cmp : PR 2) (a b yes no : PR n) (v : Fin n→Nat) :
    (tagIf cmp a b yes no).eval v=
      if tagLT cmp (a.eval v) (b.eval v) then yes.eval v else no.eval v := by
  unfold tagIf tagLT
  simp only [runEq,runTwo,runInc]
  rfl

def beforeCode (cmp : PR 2) (t u : Nat) : Bool := before cmp (uncode t) (uncode u)
theorem compareBodyEval (cmp : PR 2) (n w : Nat) :
    test (compareBody cmp) n w =
      let a := (Aperture.Batch.decode n).1
      let b := (Aperture.Batch.decode n).2
      let a' := Aperture.Batch.decode (a-1)
      let b' := Aperture.Batch.decode (b-1)
      let x := Aperture.Batch.decode a'.2
      let y := Aperture.Batch.decode b'.2
      if a=0 then (if b=0 then 0 else 1)
      else if b=0 then 0
      else if (tagLT cmp) a'.1 b'.1 then 1
      else if a'.1=b'.1 then
        if x.1=y.1 then ((unpack w)[n-1-encode x.2 y.2]?).getD 0
        else ((unpack w)[n-1-encode x.1 y.1]?).getD 0
      else 0 := by
  unfold test compareBody
  simp only [runChoose,runOne,runFirst,runSecond,runPred,tagIfRun,runEq,runInc,
    lookupEval,runPair]
  rfl

theorem compareTableExact (cmp : PR 2) (n : Nat) :
    test (compareBody cmp) n (pack (table (compareBody cmp) n)) =
      if (beforeCode cmp) (Aperture.Batch.decode n).1 (Aperture.Batch.decode n).2 then 1 else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold beforeCode
    generalize ht : uncode (Aperture.Batch.decode n).1=t
    generalize hu : uncode (Aperture.Batch.decode n).2=u
    have hn : n=encode (ParameterFreeReaders.Buchholz.code t) (ParameterFreeReaders.Buchholz.code u) := by rw [← ht,← hu,code_uncode,code_uncode,encoded]
    have hr : ∀ a b : Term, encode (ParameterFreeReaders.Buchholz.code a) (ParameterFreeReaders.Buchholz.code b)<n →
        ((table (compareBody cmp) n)[n-1-encode (ParameterFreeReaders.Buchholz.code a) (ParameterFreeReaders.Buchholz.code b)]?).getD 0 =
          if (before cmp) a b then 1 else 0 := by
      intro a b hab
      rw [tableLookupExact _ _ _ hab,ih _ hab]
      simp [beforeCode,decoded,uncode_code]
    rw [compareBodyEval,unpack_pack,hn]
    cases t with
    | zero => cases u <;> simp [ParameterFreeReaders.Buchholz.code,before,decoded]
    | cons i a t =>
      cases u with
      | zero => simp [ParameterFreeReaders.Buchholz.code,before,decoded]
      | cons j b u =>
        have hArgs := pair_strict (code_arg_lt i a t) (code_arg_lt j b u)
        have hTail := pair_strict (code_tail_lt i a t) (code_tail_lt j b u)
        rw [← hn] at hArgs hTail
        have hA := hr a b hArgs
        have hT := hr t u hTail
        rw [hn] at hA hT
        simp only [ParameterFreeReaders.Buchholz.code,decoded,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false] at hA hT ⊢
        rw [hA,hT]
        by_cases hlt : tagLT cmp i j
        · simp [hlt,before]
        · by_cases he : i=j
          · subst j
            by_cases eq : a=b
            · subst b
              simp [before,hlt]
            · have hc : ParameterFreeReaders.Buchholz.code a≠ParameterFreeReaders.Buchholz.code b := fun h => eq (code_injective h)
              simp [before,hlt,eq,hc]
          · simp [before,hlt,he]
theorem comparePRExact (cmp : PR 2) (a b : Nat) :
    test (comparePR cmp) a b = if (beforeCode cmp) a b then 1 else 0 := by
  unfold test comparePR
  simp only [runTwo,runOne,runPair]
  change test (compareBody cmp) (encode a b) (unary (tablePR (compareBody cmp)) (encode a b))=_
  rw [tableEval,compareTableExact,decoded]

#print axioms comparePRExact
end ClassicalBuchholz.GeneralNumeric
