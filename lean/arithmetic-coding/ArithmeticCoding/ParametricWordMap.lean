import ArithmeticCoding.IndexedCourse
import ArithmeticCoding.ParametricCourse
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace Aperture.Code
open Bridge Batch KB

/-- Effectively map a parameterized literal PR function over a packed list,
using the shared course of values rather than a separate evaluator. -/
def paramWordMapStep (f : PR 2) : PR 3 :=
  chooseZero (.proj 1) .zero
    (inc (pair (two f (.proj 0) (hd (.proj 1)))
      (lookupPrev (.proj 2) (.proj 1) (tl (.proj 1)))))

def paramWordMapPR (f : PR 2) : PR 2 := paramCoursePR (paramWordMapStep f)

theorem paramWordMapStepExact (f : PR 2) (p n t : Nat) :
    step3 (paramWordMapStep f) p n t=
      if n=0 then 0 else
        encode (test f p (decode (n-1)).1) (((unpack t)[n-1-(decode (n-1)).2]?).getD 0)+1 := by
  unfold step3 paramWordMapStep
  rw [runChoose,runInc,runPair,runTwo,runHd,lookupPrevExact]
  simp only [runTl,PR.eval,cons,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 3)=Fin.succ 0 by rfl,show (2:Fin 3)=Fin.succ (Fin.succ 0) by rfl]

theorem paramWordMapExact (f : PR 2) (p n : Nat) :
    test (paramWordMapPR f) n p=pack ((unpack n).map (test f p)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [paramWordMapPR,paramCoursePR_exact,paramWordMapStepExact]
    cases n with
    | zero=>simp [unpack,pack]
    | succ n=>
      rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,unpack]
      have h:(decode n).2 < n+1:=small n
      have ih' := ih _ h
      have e:=paramPrevious (paramWordMapStep f) p (n+1) (decode n).2 h
      simp only [Nat.add_sub_cancel] at e
      rw [unpack_pack,e]
      change encode (test f p (decode n).1) (test (paramWordMapPR f) (decode n).2 p)+1=_
      rw [ih']
      rfl

#print axioms paramWordMapExact
end Aperture.Code

