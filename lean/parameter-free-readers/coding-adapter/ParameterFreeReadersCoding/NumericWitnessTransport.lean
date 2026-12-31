import ParameterFreeReadersCoding.ParametricRowArithmetic

namespace ParameterFreeReaders.ObjectID
open RowRealizability RowReaders

/-- Witness expressions in the literal arithmetic sublanguage have no
function calls: they only read variables, constants and named primitives. -/
def NumericExpression (k : Nat) : Term → Prop
  | .var _ => True
  | .num _ => True
  | .prim c t u => c<k ∧ NumericExpression k t ∧ NumericExpression k u
  | _ => False

theorem numericExpressionEval {op op' : Op} {k : Nat}
    (agree : ∀ c, c<k → ∀ a b, op' c a b=op c a b)
    {t : Term} {e : List Value} {v : Value} (h : NumericExpression k t) (ev : Eval op t e v) :
    Eval op' t e v := by
  induction t generalizing e v with
  | var i => cases ev with | var he => exact .var he
  | num n => cases ev; exact .num
  | prim c t u iht ihu =>
    obtain ⟨hc,ht,hu⟩ := h
    cases ev with
    | prim ha hb =>
      rw [← agree c hc]
      exact .prim (iht ht ha) (ihu hu hb)
  | _ => exact False.elim h

def QFWitnessGenerator.retarget {op op' : Op} {truth p} (k : Nat)
    (agree : ∀ c, c<k → ∀ a b, op' c a b=op c a b)
    (G : QFWitnessGenerator op truth p) (h : ∀ ρ, NumericExpression k (G.term ρ)) :
    QFWitnessGenerator op' truth p where
  term := G.term
  witness := G.witness
  typed := G.typed
  eval ρ ν E hr := numericExpressionEval agree (h ρ) (G.eval ρ ν E hr)
  correct := G.correct

def WitnessTerm.retarget {op op' : Op} {p} (k : Nat)
    (agree : ∀ c, c<k → ∀ a b, op' c a b=op c a b)
    (G : WitnessTerm op p) (h : ∀ ρ, NumericExpression k (G.term ρ)) :
    WitnessTerm op' p where
  term := G.term
  witness := G.witness
  typed := G.typed
  eval ρ ν E hr := numericExpressionEval agree (h ρ) (G.eval ρ ν E hr)

def WitnessPlan.bounded {op truth p} (k : Nat) : WitnessPlan op truth p → Prop
  | .all sub => sub.bounded k
  | .exists _ G => ∀ ρ, NumericExpression k (G.term ρ)

def WitnessPlan.retarget {op op' : Op} {truth p} (k : Nat)
    (agree : ∀ c, c<k → ∀ a b, op' c a b=op c a b) :
    (W : WitnessPlan op truth p) → W.bounded k → WitnessPlan op' truth p
  | .all sub,h => .all (sub.retarget k agree h)
  | .exists hq G,h => .exists hq (G.retarget k agree h)

theorem qfDecideTermCongr {op op' truth} (D : AtomDecision op truth) (D' : AtomDecision op' truth)
    (same : D'.term=D.term) (p : Formula) (ρ : Nat → Nat) :
    qfDecide D' ρ p=qfDecide D ρ p := by
  induction p generalizing ρ with
  | atom s xs => simp [qfDecide,same]
  | bot => rfl
  | imp p q ip iq => simp [qfDecide,ip,iq]
  | all p ih => rfl

theorem qfProofTermCongr {op op' truth} (D : AtomDecision op truth) (D' : AtomDecision op' truth)
    (same : D'.term=D.term) (p : Formula) (ρ : Nat → Nat) :
    qfWitness D' ρ p=qfWitness D ρ p ∧ qfRefute D' ρ p=qfRefute D ρ p := by
  induction p generalizing ρ with
  | atom s xs => exact ⟨rfl,rfl⟩
  | bot => exact ⟨rfl,rfl⟩
  | imp p q ip iq =>
    constructor
    · simp [qfWitness,qfDecideTermCongr D D' same,(iq _).1,(ip _).2]
    · simp [qfRefute,(iq _).2,(ip _).1]
  | all p ih => exact ⟨rfl,rfl⟩

theorem WitnessPlan.retargetProgram {op op' : Op} {truth p} (k : Nat)
    (agree : ∀ c, c<k → ∀ a b, op' c a b=op c a b)
    (D : AtomDecision op truth) (D' : AtomDecision op' truth) (same : D'.term=D.term)
    (W : WitnessPlan op truth p) (h : W.bounded k) (ρ : Nat → Nat) :
    (W.retarget k agree h).program D' ρ=W.program D ρ := by
  induction W generalizing ρ with
  | all sub ih =>
    simp only [retarget,program,Term.lam.injEq]
    exact ih h _
  | «exists» hq G =>
    simp only [retarget,program,existsQFProgram,QFWitnessGenerator.retarget]
    congr 4
    exact (qfProofTermCongr D D' same _ _).1

def SkolemPlan.bounded {op truth p pre} (k : Nat) : SkolemPlan op truth p pre → Prop
  | .qf _ _ => True
  | .all sub => sub.bounded k
  | .exists G sub => (∀ ρ, NumericExpression k (G.term ρ)) ∧ sub.bounded k

def SkolemPlan.retarget {op op' : Op} {truth p pre} (k : Nat)
    (agree : ∀ c, c<k → ∀ a b, op' c a b=op c a b) :
    (W : SkolemPlan op truth p pre) → W.bounded k → SkolemPlan op' truth p pre
  | .qf hq ht,_ => .qf hq ht
  | .all sub,h => .all (sub.retarget k agree h)
  | .exists G sub,h => .exists (G.retarget k agree h.1) (sub.retarget k agree h.2)

theorem SkolemPlan.retargetProgram {op op' : Op} {truth p pre} (k : Nat)
    (agree : ∀ c, c<k → ∀ a b, op' c a b=op c a b)
    (D : AtomDecision op truth) (D' : AtomDecision op' truth) (same : D'.term=D.term)
    (W : SkolemPlan op truth p pre) (h : W.bounded k) (ρ : Nat → Nat) :
    (W.retarget k agree h).program D' ρ=W.program D ρ := by
  induction W generalizing ρ with
  | qf hq ht => exact (qfProofTermCongr D D' same _ _).1
  | all sub ih =>
    simp only [retarget,program,Term.lam.injEq]
    exact ih h _
  | «exists» G sub ih =>
    simp only [retarget,program,WitnessTerm.retarget]
    rw [ih h.2 (liftNumMap (fun i => ρ i+1))]

#print axioms numericExpressionEval
#print axioms WitnessPlan.retargetProgram
#print axioms SkolemPlan.retargetProgram

end ParameterFreeReaders.ObjectID
