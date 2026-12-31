import ParameterFreeReaders.FailureReadPlan

namespace ParameterFreeReaders.ObjectID
open RowReaders RowRealizability

/-- Direct addressed read is the identity-decoding specialization. -/
def failureProgress (readCode succCode cmpCode : Nat) (guard : Term) : Term :=
  plannedFailureProgress (ReadPlan.direct readCode) succCode cmpCode guard

theorem failureProgressLevelTyped {m B readCode succCode cmpCode guard}
    (hb : AtLevel m B) (hg : LevelTyped m [] guard B) :
    LevelTyped m [] (failureProgress readCode succCode cmpCode guard)
      (CReverse B (RowReaders.J .nat) FailureType) :=
  plannedFailureProgressLevelTyped hb hg

theorem failureProgressReal (op : Op) (lt : Nat → Nat → Prop) (g : Nat → Nat)
    (B : Nat → Candidate) (readCode succCode cmpCode : Nat) (guard : Term)
    (hread : ∀ i, op readCode i 0=g i)
    (hsucc : ∀ i, op succCode i 0=i+1)
    (hyes : ∀ a b, lt a b → op cmpCode a b=1)
    (hno : ∀ a b, ¬lt a b → op cmpCode a b=0)
    (hg : ∀ i E, RealComp op (B (g i)) guard E) (E : List Value) :
    RealComp op (CRev op B (RelationCandidate op (FailureAnswer lt g) lt)
      (FailurePredicate op (FailureAnswer lt g) g)) (failureProgress readCode succCode cmpCode guard) E :=
  plannedFailureProgressReal op lt g B (ReadPlan.direct readCode) succCode cmpCode guard
    (ReadPlan.directEval readCode op g hread) hsucc hyes hno hg E

def failureReader (ti guard : Term) (readCode succCode cmpCode : Nat) : Term :=
  plannedFailureReader ti guard (ReadPlan.direct readCode) succCode cmpCode

theorem failureReaderLevelTyped {m B ti guard readCode succCode cmpCode}
    (hb : AtLevel m B) (hg : LevelTyped m [] guard B)
    (ht : LevelTyped m [] ti (.arr (CReverse B (RowReaders.J .nat) FailureType)
      (.arr .nat (.arr B FailureType)))) :
    LevelTyped m [] (failureReader ti guard readCode succCode cmpCode) .nat :=
  plannedFailureReaderLevelTyped hb hg ht

theorem failureReaderReal (op : Op) (lt : Nat → Nat → Prop) (g : Nat → Nat)
    (B : Nat → Candidate) (ti guard : Term) (readCode succCode cmpCode : Nat)
    (hread : ∀ i, op readCode i 0=g i)
    (hsucc : ∀ i, op succCode i 0=i+1)
    (hyes : ∀ a b, lt a b → op cmpCode a b=1)
    (hno : ∀ a b, ¬lt a b → op cmpCode a b=0)
    (hg : ∀ i E, RealComp op (B (g i)) guard E)
    (hti : RealComp op (Arr op
      (CRev op B (RelationCandidate op (FailureAnswer lt g) lt)
        (FailurePredicate op (FailureAnswer lt g) g))
      (NumAll op (fun v => Arr op (B v) (FailurePredicate op (FailureAnswer lt g) g v)))) ti []) :
    ∃ i, RowRealizability.Eval op (failureReader ti guard readCode succCode cmpCode) [] (.num i) ∧
      ¬lt (g (i+1)) (g i) :=
  plannedFailureReaderReal op lt g B ti guard (ReadPlan.direct readCode) succCode cmpCode
    (ReadPlan.directEval readCode op g hread) hsucc hyes hno hg hti

#print axioms failureProgressLevelTyped
#print axioms failureProgressReal
#print axioms failureReaderLevelTyped
#print axioms failureReaderReal

end ParameterFreeReaders.ObjectID
