import ParameterFreeReaders.ArithmeticTruth

namespace ParameterFreeReaders.ObjectID
open RowRealizability RowReaders

/-- Negative translation of an ordinary existential arithmetic formula. -/
def existsF (p : Formula) : Formula := .imp (.all (.imp p .bot)) .bot

/-- A computational witness with exactly the numerical environment
required by the existential matrix. Unlike a bare truth assertion,
the certificate supplies actual grade-zero syntax and its evaluation. -/
structure QFWitnessGenerator (op : Op) (truth : ArithTruth) (p : Formula) where
  term : (Nat → Nat) → Term
  witness : (Nat → Nat) → Nat
  typed : ∀ ρ Γ, NumTypedEnv ρ Γ (Formula.all p).vars →
    LevelTyped 0 Γ (term ρ) .nat
  eval : ∀ ρ ν E, NumRealEnv ρ ν E (Formula.all p).vars →
    Eval op (term ρ) E (.num (witness ν))
  correct : ∀ ν, formulaTruth truth (numExtend (witness ν) ν) p

def existsQFProgram {op truth p} (D : AtomDecision op truth)
    (G : QFWitnessGenerator op truth p) (ρ : Nat → Nat) : Term :=
  .lam (.app (.lam (.app (.app (.var 1) (.var 0))
    (qfWitness D (liftNumMap (fun i => ρ i+1)) p)))
    (G.term (fun i => ρ i+1)))

theorem existsQFLevelTyped {op truth p} (D : AtomDecision op truth)
    (G : QFWitnessGenerator op truth p) (hp : p.qf)
    (ρ : Nat → Nat) (Γ : List Ty)
    (h : NumTypedEnv ρ Γ (Formula.all p).vars) :
    LevelTyped 0 Γ (existsQFProgram D G ρ) ((existsF p).readerType arithmeticAtomTy) := by
  let N := natAtLevel 0
  let P := p.readerType arithmeticAtomTy
  let K := Ty.arr .nat (.arr P .nat)
  have hP : AtLevel 0 P := p.readerTypeAtLevel arithmeticAtomTy (fun _ => J_atLevel N)
  have hK : AtLevel 0 K := arrowAtLevel N (arrowAtLevel hP N)
  have hk : NumTypedEnv (fun i => ρ i+1) (K::Γ) (Formula.all p).vars :=
    h.prefix [K]
  change LevelTyped 0 Γ _ (.arr K .nat)
  unfold existsQFProgram
  apply LevelTyped.lam hK
  apply LevelTyped.app
  · apply LevelTyped.lam N
    apply LevelTyped.app
    · exact .app (.var rfl hK) (.var rfl N)
    · exact (qfProofProgramsTyped D p hp _ _ hk.bind).1
  · exact G.typed _ _ hk

theorem existsQFReal {op truth p} (D : AtomDecision op truth)
    (G : QFWitnessGenerator op truth p) (hp : p.qf) (R : Candidate)
    (ρ ν : Nat → Nat) (E : List Value)
    (h : NumRealEnv ρ ν E (Formula.all p).vars) :
    RealComp op ((existsF p).real op R (arithmeticAtomReal op R truth) ν)
      (existsQFProgram D G ρ) E := by
  unfold existsF existsQFProgram Formula.real
  apply evalLam
  intro k hk
  have he := h.prefix [k]
  apply evalApp
  · apply evalLam
    intro v hv
    change v = .num (G.witness ν) at hv
    subst v
    apply evalApp
    · exact evalNumApp (evalVar (by rfl) hk) (.var rfl)
    · exact (qfProofProgramsReal D R p hp _ _ _ (he.bind (G.witness ν))).1 (G.correct ν)
  · exact ⟨_,G.eval _ _ _ he,rfl⟩

#print axioms existsQFLevelTyped
#print axioms existsQFReal

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowRealizability RowReaders

theorem existsVars (p : Formula) : (existsF p).vars=(Formula.all p).vars := by
  simp [existsF,Formula.vars]

/-- Arithmetic fact with an explicit effective existential witness,
possibly preceded by any finite number of numerical binders. -/
inductive WitnessPlan (op : Op) (truth : ArithTruth) : Formula → Type where
  | exists {p} (qf : p.qf) (G : QFWitnessGenerator op truth p) :
      WitnessPlan op truth (existsF p)
  | all {p} (sub : WitnessPlan op truth p) : WitnessPlan op truth (.all p)

def WitnessPlan.program {op truth p} (D : AtomDecision op truth)
    (ρ : Nat → Nat) : WitnessPlan op truth p → Term
  | .exists _ G => existsQFProgram D G ρ
  | .all sub => .lam (sub.program D (liftNumMap ρ))

theorem WitnessPlan.levelTyped {op truth p} (D : AtomDecision op truth)
    (W : WitnessPlan op truth p) (ρ : Nat → Nat) (Γ : List Ty)
    (h : NumTypedEnv ρ Γ p.vars) :
    LevelTyped 0 Γ (W.program D ρ) (p.readerType arithmeticAtomTy) := by
  induction W generalizing ρ Γ with
  | «exists» qf G =>
    exact existsQFLevelTyped D G qf ρ Γ (by simpa only [existsVars] using h)
  | all sub ih => exact .lam (natAtLevel 0) (ih _ _ h.bind)

theorem WitnessPlan.real {op truth p} (D : AtomDecision op truth)
    (W : WitnessPlan op truth p) (R : Candidate) (ρ ν : Nat → Nat)
    (E : List Value) (h : NumRealEnv ρ ν E p.vars) :
    RealComp op (p.real op R (arithmeticAtomReal op R truth) ν) (W.program D ρ) E := by
  induction W generalizing ρ ν E with
  | «exists» qf G =>
    exact existsQFReal D G qf R ρ ν E (by simpa only [existsVars] using h)
  | all sub ih =>
    apply evalNumLam
    intro n
    exact ih _ _ _ (h.bind n)

theorem WitnessPlan.closedLevelTyped {op truth p} (D : AtomDecision op truth)
    (W : WitnessPlan op truth p) (hc : p.vars=[]) :
    LevelTyped 0 [] (W.program D id) (p.readerType arithmeticAtomTy) := by
  apply W.levelTyped D
  intro i hi; rw [hc] at hi; cases hi

theorem WitnessPlan.closedReal {op truth p} (D : AtomDecision op truth)
    (W : WitnessPlan op truth p) (hc : p.vars=[]) (R : Candidate) (ν : Nat → Nat) :
    RealComp op (p.real op R (arithmeticAtomReal op R truth) ν) (W.program D id) [] := by
  apply W.real D
  intro i hi; rw [hc] at hi; cases hi

#print axioms WitnessPlan.closedLevelTyped
#print axioms WitnessPlan.closedReal

end ParameterFreeReaders.ObjectID
