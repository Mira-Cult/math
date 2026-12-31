import ParameterFreeReadersCoding.DomainArithmetic

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Code Buchholz RowRealizability

def headMatrix : Formula :=
  .imp (.imp (eqGraph 0 0 (.var 1) (.lit 0)) .bot)
    ((memberAtom (.var 0) (.var 1)).conj (.atom 0 [.lit 8,.var 0,.lit 0,.var 1]))

def headStatement : Formula := .all (existsF headMatrix)

theorem headMatrixCorrect (ν : Nat → Nat)
    (ha : ν 0=unary principalHeadPR (ν 1)) :
    formulaTruth prefixTruth ν headMatrix := by
  intro hn hneg
  change ¬prefixTruth 0 [0,ν 1,0] at hn
  have hne : uncode (ν 1)≠.zero := by
    intro h
    have hc := congrArg code h
    simp only [code_uncode,code] at hc
    exact hn ((extTruthEq prefixOtherPR _ _).mpr hc)
  have h := firstHeadWitness (uncode (ν 1)) hne
  dsimp only at h
  simp only [code_uncode,← ha] at h
  apply hneg
  · apply (memberTruth _ _).mpr
    exact (principalMemberExact (principalDecode (ν 0)) (uncode (ν 1))).mp
      (by simpa only [codePrincipalDecode,code_uncode] using h.1)
  · exact (prefixBoundTruth _ _ _).mpr h.2

theorem firstHeadSlot (x : Nat) : prefixOp 7 x 0=unary principalHeadPR x := by
  unfold prefixOp
  rw [Numeric.dispatcherExact]
  change test (one principalHeadPR (.proj 0)) x 0=_
  rfl

def headWitness : QFWitnessGenerator prefixOp prefixTruth headMatrix where
  term ρ := .prim 7 (.var (ρ 0)) (.num 0)
  witness ν := unary principalHeadPR (ν 0)
  typed := by
    intro ρ Γ h
    exact .prim (.var (h 0 (by decide)) (natAtLevel 0)) .num
  eval := by
    intro ρ ν E h
    rw [← firstHeadSlot]
    exact .prim (.var (h 0 (by decide))) .num
  correct := fun ν => headMatrixCorrect (numExtend _ ν) rfl

def headPlan : WitnessPlan prefixOp prefixTruth headStatement :=
  .all (.exists (by simp [headMatrix,Formula.qf,Formula.conj,Formula.neg,eqGraph,memberAtom]) headWitness)

def headAxiom (n : Nat) : ExtendedIDAxiom prefixSignature n :=
  .witnessed headStatement (by decide) (by decide) headPlan

def noPredecessorStatement : Formula :=
  .all (.imp (ltAtom (.var 0) (.lit 0)) .bot)

theorem noPredecessorTruth (ν : Nat → Nat) :
    formulaTruth prefixTruth ν noPredecessorStatement := by
  intro x hx
  change test comparePR x 0=1 at hx
  have h := (comparePRTerm (uncode x) .zero).mp (by simpa [code_uncode,code] using hx)
  have hzero (a : Buchholz.Term) (hh : LT a .zero) : False := by cases hh
  exact hzero _ h

def noPredecessorAxiom (n : Nat) : ExtendedIDAxiom prefixSignature n :=
  .universal noPredecessorStatement
    (by simp [noPredecessorStatement,Formula.universalQF,Formula.qf,ltAtom])
    (by decide) (by decide) noPredecessorTruth

#print axioms headMatrixCorrect
#print axioms noPredecessorTruth

end ParameterFreeReaders.ObjectID
