import ParameterFreeReadersCoding.WitnessFormulaTransport
import ParameterFreeReadersCoding.CandidateTruth
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code
open PRSource (graphAtom)

def localBool : NamedTy→Bool
  | .nat | .var _ | .named _=>true
  | .arr a b=>localBool a && localBool b
  | .all _=>false

theorem localBoolExact (a : NamedTy) : localBool a=true ↔ a.localType := by
  induction a <;> simp_all [localBool,NamedTy.localType]

theorem localBoolSubst (a : NamedTy) (σ : Nat→NamedTy) (hσ : ∀ i,(σ i).localType) :
    localBool (a.subst σ)=localBool a := by
  apply Bool.eq_iff_iff.mpr
  rw [localBoolExact,localBoolExact,localSubstIff a σ hσ]

def read (C : Formula) (v : NTerm) : Formula := inst C v NTerm.var

def pairIndexPR : PR 2 := pair (.proj 0) (.proj 1)

/-- The unary set template for the tag-column of W.  Its own principal
number index is fresh; old number parameters are shifted twice under
the index and existential pair-code binders. -/
def slice (W : Formula) (tag : NTerm) : Formula :=
  .ex (.conj (graphAtom pairIndexPR [(tag.rename Nat.succ).rename Nat.succ,.var 1] (.var 0))
      (inst W (.var 0) (env 2)))

def fieldMember (W : Formula) (tag : Nat) (v : NTerm) : Formula := read (slice W (.num tag)) v

def extendAssignment (U : Formula) (ρ : Nat→Formula) : Nat→Formula
  | 0=>U
  | i+1=>ρ i

def shiftAssignments (ρ : Nat→Formula) (n : Nat) : Nat→Formula :=
  match n with
  | 0=>ρ
  | k+1=>shiftPred ∘ shiftAssignments ρ k

def shiftPredN (W : Formula) (n : Nat) : Formula :=
  match n with
  | 0=>W
  | k+1=>shiftPred (shiftPredN W k)

/-- Actual arithmetic bad-witness formula W_A(v,w) for a finite
positive named type. A witness set w is a supplied unary formula
template with ordinary numerical parameters; no satisfaction predicate
or quantified set variable enters the syntax. The .arr branch uses
only its local domain candidate and recurses on the codomain; .all
stores the quantified set as an explicit witness column. -/
def badWitness (s : RuntimeSymbols) (a : NamedTy)
    (names ρ : Nat→Formula) (v : NTerm) (w : Formula) : Formula :=
  match a with
  | .nat | .var _ | .named _ => (read (localPred s names ρ a) v).neg
  | .arr A C =>
    if localBool (.arr A C) then (read (localPred s names ρ (.arr A C)) v).neg
    else
      let w₂ := shiftPredN w 2
      let family := slice w₂ (.num 2)
      let names₂ := shiftAssignments names 2
      let ρ₂ := shiftAssignments ρ 2
      let wg := Formula.all (.disj
        (badWitness s C (shiftAssignments names 3) (shiftAssignments ρ 3) (.var 0)
          (slice (shiftPred family) (.var 0))) (retOK s (.var 0) (.var 1)))
      .disj (.arith s.lambda [v] false)
        (.ex (.ex (.conj (fieldMember w₂ 0 (.var 1))
          (.conj (fieldMember w₂ 1 (.var 0))
            (.conj (read (localPred s names₂ ρ₂ A) (.var 1))
              (.conj wg (callOK s ((v.rename Nat.succ).rename Nat.succ) (.var 1) (.var 0)).neg))))))
  | .all C =>
      let w₁ := shiftPred w
      let U := slice w₁ (.num 0)
      let family := slice w₁ (.num 2)
      let wg := Formula.all (.disj
        (badWitness s C (shiftAssignments names 2)
          (extendAssignment (shiftPred U) (shiftAssignments ρ 2)) (.var 0)
          (slice (shiftPred family) (.var 0))) (retOK s (.var 0) (.var 1)))
      .disj (.arith s.poly [v] false)
        (.ex (.conj (fieldMember w₁ 1 (.var 0)) (.conj wg (openOK s (v.rename Nat.succ) (.var 0)).neg)))
termination_by structural a

/-- Witnessed good-continuation predicate with one supplied family W.
The family slice at each bad return is built arithmetically. -/
def witnessedGood (s : RuntimeSymbols) (a : NamedTy) (names ρ : Nat→Formula) (k : NTerm) (W : Formula) : Formula :=
  .all (.disj (badWitness s a (shiftPred ∘ names) (shiftPred ∘ ρ) (.var 0) (slice (shiftPred W) (.var 0)))
    (retOK s (.var 0) (k.rename Nat.succ)))

theorem badWitnessLocal (s : RuntimeSymbols) (a : NamedTy) (ha : a.localType)
    (names ρ : Nat→Formula) (v : NTerm) (w : Formula) :
    badWitness s a names ρ v w=(read (localPred s names ρ a) v).neg := by
  cases a with
  | nat | var | named=>rfl
  | arr A C=>
    rw [badWitness]
    have h := (localBoolExact _).mpr ha
    simp [h]
  | all C=>exact False.elim ha

#print axioms localBoolExact
#print axioms localBoolSubst
#print axioms badWitnessLocal
end ParameterFreeReaders.Buchholz.ID.Candidates
