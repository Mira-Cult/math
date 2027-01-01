import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeLabelRelabel
import ArithmeticCoding.ParametricCourse
import ArithmeticCoding.IndexedCourse
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace ClassicalBuchholz.RelativeWordHost
open Aperture.Bridge Aperture.Batch Aperture.Code Aperture.KB
open ParameterFreeReaders.Buchholz.Relative
open ClassicalBuchholz.FullNumeric.ModelSyntax (node)

def paramUWordStep (f : PR 2) : PR 3 :=
  let n : PR 3 := .proj 1
  let z := one pred n
  let i := one first z
  let a := one first (one second z)
  let t := one second (one second z)
  let old := fun k => lookupPrev (.proj 2) n k
  chooseZero n .zero (inc (pair i (pair (chooseZero i (two f (.proj 0) a) (old a)) (old t))))

def paramUWordPR (f : PR 2) : PR 2 := paramCoursePR (paramUWordStep f)

theorem paramUWordStepExact (f : PR 2) (p n table : Nat) :
    step3 (paramUWordStep f) p n table=if n=0 then 0 else
      let i:=(decode (n-1)).1
      let a:=(decode (decode (n-1)).2).1
      let t:=(decode (decode (n-1)).2).2
      encode i (encode (if i=0 then test f p a else ((unpack table)[n-1-a]?).getD 0)
        (((unpack table)[n-1-t]?).getD 0))+1 := by
  unfold step3 paramUWordStep
  rw [runChoose,runInc,runPair,runPair,runChoose,runTwo,lookupPrevExact,lookupPrevExact]
  simp only [runOne,runFirst,runSecond,runPred,PR.eval,cons,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]

theorem paramUWordExact (f : PR 2) (p n : Nat) :
    test (paramUWordPR f) n p=wordCode (map (test f p) (readWord n)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [paramUWordPR,paramCoursePR_exact,paramUWordStepExact]
    cases n with
    | zero=>simp [readWord,wordCode,map]
    | succ n=>
      rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
      have h:=childBound (decode n).1 (decode (decode n).2).1 (decode (decode n).2).2
      rw [nodeNat,encoded,encoded] at h
      have ea:=paramPrevious (paramUWordStep f) p (n+1) (decode (decode n).2).1 h.1
      have et:=paramPrevious (paramUWordStep f) p (n+1) (decode (decode n).2).2 h.2
      simp only [Nat.add_sub_cancel] at ea et
      rw [unpack_pack]
      dsimp only
      rw [ea,et]
      by_cases e:(decode n).1=0
      · rw [ite_eq_left e,readWord,ite_eq_left e]
        change encode (decode n).1 (encode (test f p (decode (decode n).2).1)
          (test (paramUWordPR f) (decode (decode n).2).2 p))+1 =
          node 0 (test f p (decode (decode n).2).1) (wordCode (map (test f p) (readWord (decode (decode n).2).2)))
        rw [ih _ h.2,nodeNat,e]
      · rw [ite_eq_right e,readWord,ite_eq_right e]
        change encode (decode n).1 (encode (test (paramUWordPR f) (decode (decode n).2).1 p)
          (test (paramUWordPR f) (decode (decode n).2).2 p))+1 =
          node (decode n).1 (wordCode (map (test f p) (readWord (decode (decode n).2).1)))
            (wordCode (map (test f p) (readWord (decode (decode n).2).2)))
        rw [ih _ h.1,ih _ h.2,nodeNat]

def paramULabelPR (f : PR 2) : PR 2 :=
  let i := one first (.proj 0 : PR 2)
  let w := one second (.proj 0 : PR 2)
  pair i (chooseZero w .zero (inc (two (paramUWordPR f) (one pred w) (.proj 1))))

theorem paramULabelExact (f : PR 2) (p t : Nat) :
    test (paramULabelPR f) t p=mapUCode (test f p) t := by
  unfold test paramULabelPR
  rw [runPair,runOne,runFirst,runChoose]
  simp only [runOne,runSecond,runInc,runTwo,runPred,PR.eval,cons,Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl]
  unfold mapUCode decodeLabel labelCode
  rw [pairNat]
  dsimp only
  by_cases h:(decode t).2=0
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    rw [paramUWordExact]
    rfl

#print axioms paramULabelExact
end ClassicalBuchholz.RelativeWordHost

