import L2Logic.ACA0Certificate

/-! The prenex arithmetical hierarchy at level one, over the same
two-sorted language as the ACA₀ checker. Bounded quantifiers require
that the bound term not contain the bound variable. The usual
`∃x<t` is expressed by negating a bounded universal. -/
set_option autoImplicit false
namespace L2Logic.RCA0
open L2Logic.L2

def boundedCheck : Form → Bool
  | .eq .. | .lt .. | .mem .. => true
  | .imp p q => boundedCheck p && boundedCheck q
  | .neg p => boundedCheck p
  | .all0 x (.imp (.lt (.var y) t) p) =>
    decide (x=y) && decide (x∉t.vars) && boundedCheck p
  | _ => false

def Bounded : Form → Prop
  | .eq .. | .lt .. | .mem .. => True
  | .imp p q => Bounded p ∧ Bounded q
  | .neg p => Bounded p
  | .all0 x (.imp (.lt (.var y) t) p) =>
    (x=y ∧ x∉t.vars) ∧ Bounded p
  | _ => False

theorem boundedExact (p : Form) : boundedCheck p=true ↔ Bounded p := by
  fun_induction boundedCheck p <;> simp_all [Bounded]

theorem boundedArith (p : Form) : Bounded p → IsArith p := by
  fun_induction boundedCheck p <;> simp_all [Bounded,IsArith]

def sigmaCheck : Form → Bool
  | p@(.neg (.all0 _ (.neg q))) => boundedCheck p || sigmaCheck q
  | p => boundedCheck p

def SigmaOne : Form → Prop
  | p@(.neg (.all0 _ (.neg q))) => Bounded p ∨ SigmaOne q
  | p => Bounded p

def piCheck : Form → Bool
  | p@(.all0 _ q) => boundedCheck p || piCheck q
  | p => boundedCheck p

def PiOne : Form → Prop
  | p@(.all0 _ q) => Bounded p ∨ PiOne q
  | p => Bounded p

theorem sigmaExact (p : Form) : sigmaCheck p=true ↔ SigmaOne p := by
  fun_induction sigmaCheck p <;> simp_all [SigmaOne,boundedExact]

theorem piExact (p : Form) : piCheck p=true ↔ PiOne p := by
  fun_induction piCheck p <;> simp_all [PiOne,boundedExact]

theorem sigmaArith (p : Form) : SigmaOne p → IsArith p := by
  fun_induction sigmaCheck p <;> simp_all [SigmaOne,IsArith,boundedArith]
  intro h
  rcases h with h|h
  · have vh := boundedArith _ h
    exact vh
  · apply_assumption
    assumption

theorem piArith (p : Form) : PiOne p → IsArith p := by
  fun_induction piCheck p <;> simp_all [PiOne,IsArith,boundedArith]
  intro h
  rcases h with h|h
  · have vh := boundedArith _ h
    exact vh
  · apply_assumption
    assumption

/-- Sigma/Pi presentations are explicit. The equivalence premise is
part of the actual formula, not a hidden metatheoretic side condition. -/
structure DeltaData where
  x : Nat
  X : Nat
  p : Form
  q : Form

def DeltaData.formula (d : DeltaData) : Form :=
  .imp (.all0 d.x (.iff d.p d.q)) (CodedOmega.arithCA d.x d.X d.p)

def DeltaData.Valid (d : DeltaData) : Prop :=
  ((SigmaOne d.p ∧ PiOne d.q) ∧ d.X∉d.p.freeSetVars) ∧ d.X∉d.q.freeSetVars

def DeltaData.validb (d : DeltaData) : Bool :=
  sigmaCheck d.p && piCheck d.q && decide (d.X∉d.p.freeSetVars) &&
    decide (d.X∉d.q.freeSetVars)

theorem DeltaData.validbExact (d : DeltaData) :
    d.validb=true ↔ d.Valid := by
  simp [DeltaData.validb,DeltaData.Valid,sigmaExact,piExact]

def readDelta : Form → Option DeltaData
  | .imp (.all0 x (.neg (.imp (.imp p q) (.neg _)))) (.neg (.all1 X (.neg _))) =>
    some ⟨x,X,p,q⟩
  | _ => none

theorem readDeltaFormula (d : DeltaData) : readDelta d.formula = some d := by
  cases d
  rfl

def DeltaAxiom (p : Form) : Prop :=
  ∃ d : DeltaData, d.Valid ∧ d.formula=p

def deltaCheck (p : Form) : Bool :=
  match readDelta p with
  | some d => d.validb && decide (d.formula=p)
  | none => false

theorem deltaExact (p : Form) : deltaCheck p=true ↔ DeltaAxiom p := by
  constructor
  · intro h
    unfold deltaCheck at h
    split at h
    · rename_i d hd
      simp only [Bool.and_eq_true,decide_eq_true_eq,DeltaData.validbExact] at h
      exact ⟨d,h⟩
    · contradiction
  · rintro ⟨d,h,rfl⟩
    simp [deltaCheck,readDeltaFormula,d.validbExact.mpr h]

#print axioms boundedExact
#print axioms sigmaExact
#print axioms piExact
#print axioms sigmaArith
#print axioms piArith
#print axioms deltaExact
end L2Logic.RCA0
