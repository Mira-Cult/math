import ParameterFreeReaders.ArithmeticWitness

namespace ParameterFreeReaders.ObjectID
open RowRealizability RowReaders

/-- A literal numerical witness computation. Its arithmetic correctness
can be checked at the matrix of a complete finite Skolem plan, rather
than demanding a valid existential matrix before later witnesses run. -/
structure WitnessTerm (op : Op) (p : Formula) where
  term : (Nat → Nat) → Term
  witness : (Nat → Nat) → Nat
  typed : ∀ ρ Γ, NumTypedEnv ρ Γ (Formula.all p).vars →
    LevelTyped 0 Γ (term ρ) .nat
  eval : ∀ ρ ν E, NumRealEnv ρ ν E (Formula.all p).vars →
    Eval op (term ρ) E (.num (witness ν))

def popNum (ν : Nat → Nat) : Nat → Nat := fun i => ν (i+1)

theorem popExtend (n : Nat) (ν : Nat → Nat) : popNum (numExtend n ν)=ν := rfl

/-- Finite arithmetic quantifier plans, with explicit effective
existential witnesses and a terminal QF truth check. The path
condition is strengthened by each chosen existential value. This
allows successive existential witnesses to depend on earlier ones. -/
inductive SkolemPlan (op : Op) (truth : ArithTruth) :
    (p : Formula) → ((Nat → Nat) → Prop) → Type where
  | qf {p pre} (hp : p.qf) (ht : ∀ ν, pre ν → formulaTruth truth ν p) :
      SkolemPlan op truth p pre
  | all {p pre} (sub : SkolemPlan op truth p (fun ν => pre (popNum ν))) :
      SkolemPlan op truth (.all p) pre
  | exists {p pre} (G : WitnessTerm op p)
      (sub : SkolemPlan op truth p
        (fun ν => pre (popNum ν) ∧ ν 0=G.witness (popNum ν))) :
      SkolemPlan op truth (existsF p) pre

def SkolemPlan.program {op truth p pre} (D : AtomDecision op truth)
    (ρ : Nat → Nat) : SkolemPlan op truth p pre → Term
  | .qf _ _ => qfWitness D ρ p
  | .all sub => .lam (sub.program D (liftNumMap ρ))
  | .exists G sub =>
    .lam (.app (.lam (.app (.app (.var 1) (.var 0))
      (sub.program D (liftNumMap (fun i => ρ i+1)))))
      (G.term (fun i => ρ i+1)))

theorem SkolemPlan.levelTyped {op truth p pre} (D : AtomDecision op truth)
    (W : SkolemPlan op truth p pre) (ρ : Nat → Nat) (Γ : List Ty)
    (h : NumTypedEnv ρ Γ p.vars) :
    LevelTyped 0 Γ (W.program D ρ) (p.readerType arithmeticAtomTy) := by
  induction W generalizing ρ Γ with
  | qf hp ht => exact (qfProofProgramsTyped D _ hp ρ Γ h).1
  | all sub ih => exact .lam (natAtLevel 0) (ih _ _ h.bind)
  | @«exists» body pre G sub ih =>
    let N := natAtLevel 0
    let P := body.readerType arithmeticAtomTy
    let K := Ty.arr .nat (.arr P .nat)
    have hP : AtLevel 0 P := body.readerTypeAtLevel arithmeticAtomTy (fun _ => J_atLevel N)
    have hK : AtLevel 0 K := arrowAtLevel N (arrowAtLevel hP N)
    have he : NumTypedEnv ρ Γ (Formula.all body).vars := by simpa only [existsVars] using h
    have hk : NumTypedEnv (fun i => ρ i+1) (K::Γ) (Formula.all body).vars := he.prefix [K]
    change LevelTyped 0 Γ _ (.arr K .nat)
    unfold SkolemPlan.program
    apply LevelTyped.lam hK
    apply LevelTyped.app
    · apply LevelTyped.lam N
      apply LevelTyped.app
      · exact .app (.var rfl hK) (.var rfl N)
      · exact ih _ _ hk.bind
    · exact G.typed _ _ hk

theorem SkolemPlan.real {op truth p pre} (D : AtomDecision op truth)
    (W : SkolemPlan op truth p pre) (R : Candidate)
    (ρ ν : Nat → Nat) (E : List Value)
    (h : NumRealEnv ρ ν E p.vars) (hp : pre ν) :
    RealComp op (p.real op R (arithmeticAtomReal op R truth) ν) (W.program D ρ) E := by
  induction W generalizing ρ ν E with
  | qf hq ht =>
    exact (qfProofProgramsReal D R _ hq _ _ _ h).1 (ht ν hp)
  | all sub ih =>
    apply evalNumLam
    intro n
    exact ih _ _ _ (h.bind n) (by simpa only [popExtend] using hp)
  | @«exists» body pre G sub ih =>
    unfold SkolemPlan.program existsF Formula.real
    apply evalLam
    intro k hk
    have he : NumRealEnv ρ ν E (Formula.all body).vars := by simpa only [existsVars] using h
    have hk' := he.prefix [k]
    apply evalApp
    · apply evalLam
      intro v hv
      change v=.num (G.witness ν) at hv
      subst v
      apply evalApp
      · exact evalNumApp (evalVar (by rfl) hk) (.var rfl)
      · exact ih _ _ _ (hk'.bind (G.witness ν)) (by simp [popExtend,hp,numExtend])
    · exact ⟨_,G.eval _ _ _ hk',rfl⟩

theorem SkolemPlan.closedLevelTyped {op truth p pre} (D : AtomDecision op truth)
    (W : SkolemPlan op truth p pre) (hc : p.vars=[]) :
    LevelTyped 0 [] (W.program D id) (p.readerType arithmeticAtomTy) := by
  apply W.levelTyped D
  intro i hi; rw [hc] at hi; cases hi

theorem SkolemPlan.closedReal {op truth p pre} (D : AtomDecision op truth)
    (W : SkolemPlan op truth p pre) (hc : p.vars=[]) (R : Candidate) (ν : Nat → Nat)
    (hp : pre ν) :
    RealComp op (p.real op R (arithmeticAtomReal op R truth) ν) (W.program D id) [] := by
  apply W.real D
  · intro i hi; rw [hc] at hi; cases hi
  · exact hp

#print axioms SkolemPlan.closedLevelTyped
#print axioms SkolemPlan.closedReal

end ParameterFreeReaders.ObjectID
