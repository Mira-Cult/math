import ParameterFreeReadersCoding.PrefixArithmetic
import ParameterFreeReadersCoding.NumericWitnessTransport

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Code RowRealizability RowReaders

/-- Extending the finite ABI is permitted to change only new slots.
This is sufficient for every arithmetic proof in the finite row compiler. -/
def prefixLimit : Nat := prefixSource.length+8

structure PrefixModel where
  op : Op
  agree : ∀ c, c<prefixLimit → ∀ a b, op c a b=prefixOp c a b
  external : AtomReal

theorem PrefixModel.dispatch (M : PrefixModel) :
    ExtensionDispatch M.op prefixSource.length (prefixSource.length+6)
      (prefixSource.length+7) prefixOtherPR := by
  constructor
  · intro j hj a b
    rw [M.agree _ (by unfold prefixLimit; omega)]
    exact (extendedDispatchAppend prefixSource prefixOtherPR).base j hj a b
  · intro a
    rw [M.agree _ (by unfold prefixLimit; omega)]
    exact (extendedDispatchAppend prefixSource prefixOtherPR).succ a
  · intro a b
    rw [M.agree _ (by unfold prefixLimit; omega)]
    exact (extendedDispatchAppend prefixSource prefixOtherPR).extra a b

def PrefixModel.signature (M : PrefixModel) : ExtendedArithmetic M.op :=
  literalExtendedArithmetic M.dispatch

def PrefixModel.base (M : PrefixModel) : AtomReal :=
  M.signature.expand M.external

def PrefixModel.concrete : PrefixModel :=
  ⟨prefixOp,fun _ _ _ _ => rfl,prefixSignature.base⟩

theorem PrefixModel.concreteBase : PrefixModel.concrete.base=prefixSignature.base :=
  prefixSignature.expandOriginal

theorem universalTermCongr {op op' truth} (D : AtomDecision op truth) (D' : AtomDecision op' truth)
    (same : D'.term=D.term) (p : Formula) (ρ : Nat → Nat) :
    universalQFProgram D' ρ p=universalQFProgram D ρ p := by
  induction p generalizing ρ with
  | atom | bot | imp => exact (qfProofTermCongr D D' same _ _).1
  | all p ih => simp [universalQFProgram,ih]

def ExtendedIDAxiom.numericBounded {op A m} (k : Nat) : @ExtendedIDAxiom op A m → Prop
  | .witnessed _ _ _ w => w.bounded k
  | .skolem _ _ _ w => w.bounded k
  | _ => True

/-- Interpret the same proof program in any supported expansion. Only literal
numeric witness expressions must be shown to use the prefix ABI. -/
theorem PrefixModel.axiomReal (M : PrefixModel) {m : Nat}
    (a : ExtendedIDAxiom prefixSignature m) (h : a.numericBounded prefixLimit)
    (R : Candidate) (ν : Nat → Nat) :
    RealComp M.op (a.formula.real M.op R (rowInterpretation M.op R M.base m) ν) a.program [] := by
  cases a with
  | id ax ha => exact ax.expandedReal M.signature M.external R ha ν
  | equality Q hQ => exact M.signature.expandedEqReal M.external R m Q ν
  | universal p hq hc harith ht =>
    let a' : ExtendedIDAxiom M.signature m := .universal p hq hc harith ht
    change RealComp M.op (p.real M.op R (rowInterpretation M.op R M.base m) ν)
      (universalQFProgram prefixSignature.decide id p) []
    rw [← universalTermCongr prefixSignature.decide M.signature.decide rfl p id]
    exact a'.programExpandedReal M.external R ν
  | witnessed p hc harith W =>
    let W' := W.retarget prefixLimit M.agree h
    let a' : ExtendedIDAxiom M.signature m := .witnessed p hc harith W'
    have he : a'.program = (ExtendedIDAxiom.witnessed (A:=prefixSignature) (n:=m) p hc harith W).program :=
      W.retargetProgram prefixLimit M.agree prefixSignature.decide M.signature.decide rfl h id
    rw [← he]
    exact a'.programExpandedReal M.external R ν
  | skolem p hc harith W =>
    let W' := W.retarget prefixLimit M.agree h
    let a' : ExtendedIDAxiom M.signature m := .skolem p hc harith W'
    have he : a'.program = (ExtendedIDAxiom.skolem (A:=prefixSignature) (n:=m) p hc harith W).program :=
      W.retargetProgram prefixLimit M.agree prefixSignature.decide M.signature.decide rfl h id
    rw [← he]
    exact a'.programExpandedReal M.external R ν

macro "prefix_bounded" : tactic =>
  `(tactic| repeat (first | decide | intro ρ | constructor))

#print axioms PrefixModel.axiomReal

end ParameterFreeReaders.ObjectID
