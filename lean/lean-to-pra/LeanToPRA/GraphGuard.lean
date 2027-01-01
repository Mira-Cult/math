import LeanToPRA.FiniteGraph
import LeanToPRA.Representation

set_option autoImplicit false
namespace LeanToPRA.FiniteGraph
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB

/-- Numerical validity uses the same packed representation as the
operation. The finite scan is an actual primitive recursion. -/
def productPR : PR 2 := .recN .zero (add (.proj 0) (.proj 2))

theorem productExact (a b : Nat) : test productPR a b=a*b := by
  induction a with
  | zero=>exact (Nat.zero_mul b).symm
  | succ a ih =>
    change (add (.proj (0:Fin 3)) (.proj 2)).eval (cons (test productPR a b) (cons a (cons b Fin.elim0)))=_
    rw [runAdd]
    change test productPR a b+b=_
    rw [ih,Nat.succ_mul]

def bitStep : PR 3 :=
    chooseZero (.proj 0) .zero
      (eqIf (two wordGetDPR (.proj 1) (.proj 2)) .zero (constant 1)
        (eqIf (two wordGetDPR (.proj 1) (.proj 2)) (constant 1) (constant 1) .zero))

def bitPrefixPR : PR 2 := .recN (constant 1) bitStep

theorem bitStepExact (p i w : Nat) :
    bitStep.eval (cons p (cons i (cons w Fin.elim0))) =
      if p=0 then 0 else if test wordGetDPR i w=0 then 1 else if test wordGetDPR i w=1 then 1 else 0 := by
  unfold bitStep
  simp only [runChoose,runEq,runTwo,runConstant]
  rfl

theorem bitPrefixSucc (n w : Nat) :
    test bitPrefixPR (n+1) w =
      if test bitPrefixPR n w=0 then 0
      else if test wordGetDPR n w=0 then 1 else if test wordGetDPR n w=1 then 1 else 0 := by
  change bitStep.eval (cons (test bitPrefixPR n w) (cons n (cons w Fin.elim0)))=_
  rw [bitStepExact]

theorem bitPrefixIsBit (n w : Nat) : test bitPrefixPR n w=0 ∨ test bitPrefixPR n w=1 := by
  cases n with
  | zero=>exact .inr rfl
  | succ n=>rw [bitPrefixSucc]; split <;> (try split) <;> (try split) <;> omega

theorem bitPrefixExact (n : Nat) (w : List Nat) :
    test bitPrefixPR n (pack w)=1 ↔ ∀ i<n,(w[i]?).getD 0≤1 := by
  induction n with
  | zero =>
    change 1=1 ↔ _
    simp
  | succ n ih =>
    rw [bitPrefixSucc,wordGetDExact]
    have hb:=bitPrefixIsBit n (pack w)
    by_cases e:test bitPrefixPR n (pack w)=0
    · have hnot : ¬ ∀ i<n,(w[i]?).getD 0≤1 := fun h=>by have h' := ih.mpr h; omega
      rw [ite_eq_left e]
      constructor
      · omega
      · intro h
        exact False.elim (hnot fun i hi=>h i (by omega))
    · have hold:=ih.mp (hb.resolve_left e)
      rw [ite_eq_right e]
      constructor
      · intro h i hi
        by_cases hi':i=n
        · subst i
          split at h <;> (try split at h) <;> omega
        · exact hold i (by omega)
      · intro h
        have he:=h n (by omega)
        split <;> (try split) <;> omega

def graphValidPR : PR 1 :=
  let n := one first (.proj 0)
  let w := one second (.proj 0)
  let len := one wordLengthPR w
  eqIf len (two productPR n n) (two bitPrefixPR len w) .zero

theorem graphValidExact (c : Nat) : unary graphValidPR c=1 ↔ valid c := by
  unfold unary graphValidPR
  simp only [runEq,runOne,runFirst,runSecond,runTwo]
  let n := (decode c).1
  let w := unpack (decode c).2
  change (if unary wordLengthPR (decode c).2=test productPR n n then
    test bitPrefixPR (unary wordLengthPR (decode c).2) (decode c).2 else 0)=1 ↔ WellFormed n w
  rw [←show pack w=(decode c).2 from pack_unpack _,wordLengthExact,productExact]
  unfold WellFormed
  by_cases h:w.length=n*n
  · rw [ite_eq_left h,bitPrefixExact]
    simp only [List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro hh
      refine ⟨h,?_⟩
      intro a ha
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp ha
      have o:=hh i hi
      rw [List.getElem?_eq_getElem hi,Option.getD_some,eq] at o
      exact o
    · intro h i hi
      rw [List.getElem?_eq_getElem hi,Option.getD_some]
      exact h.2 _ (List.getElem_mem hi)
  · simp [h]

instance graphRepresentation : PRARepresentation PackedAdjacencyKey Graph where
  toRepresentation := representation
  guardPR := graphValidPR
  guardExact := graphValidExact

def edgeOperation : BinaryPRAOperation graphRepresentation naturalRepresentation edgeBit :=
  ⟨edgePR,edgeCode⟩

#print axioms graphValidExact
end LeanToPRA.FiniteGraph
