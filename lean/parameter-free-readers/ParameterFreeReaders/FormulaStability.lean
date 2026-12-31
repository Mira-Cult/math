import ParameterFreeReaders.ObjectIDCompiler

namespace ParameterFreeReaders.ObjectID
open RowReaders RowRealizability

/-- All object atoms have double-negation type, including row atoms.
A single closed term stabilizes each complete formula, uniformly in
every numerical parameter. -/
def Formula.stabilityTerm : Formula → Term
  | .atom _ _ => stJ
  | .bot => stBot
  | .imp _ q => .app stArrow q.stabilityTerm
  | .all p => .app stArrow p.stabilityTerm

/-- The outer lambda closures of the fixed stability combinators. -/
def outerClosure (t : Term) (e : List Value) : Value :=
  match t with
  | .lam b => .lam b e
  | _ => .num 0

def arrowClosure (a : Value) (e : List Value) : Value :=
  match stArrow with
  | .lam b => outerClosure b (a::e)
  | _ => .num 0

def Formula.stabilityValue (e : List Value) : Formula → Value
  | .atom _ _ => outerClosure stJ e
  | .bot => outerClosure stBot e
  | .imp _ q => arrowClosure (q.stabilityValue e) e
  | .all p => arrowClosure (p.stabilityValue e) e

theorem Formula.stabilityEval (op : Op) (e : List Value) (p : Formula) :
    Eval op p.stabilityTerm e (p.stabilityValue e) := by
  induction p with
  | atom => exact .lam
  | bot => exact .lam
  | imp p q ip iq => exact .app .lam iq (.beta .lam)
  | all p ih => exact .app .lam ih (.beta .lam)

theorem Formula.stabilityTyped (baseTy : Nat → Ty) (hpf : ∀ i, (baseTy i).parameterFree)
    (p : Formula) :
    Typed [] p.stabilityTerm
      (.arr (J (p.readerType (fun i => J (baseTy i)))) (p.readerType (fun i => J (baseTy i)))) := by
  have hp : ∀ i, (J (baseTy i)).parameterFree := fun i => J_pf (hpf i)
  induction p with
  | atom i => exact stJTyped (hpf i)
  | bot => exact stBotTyped
  | imp p q ip iq =>
    exact .app (stArrowTyped (p.readerTypePF _ hp) (q.readerTypePF _ hp)) iq
  | all p ih => exact .app (stArrowTyped True.intro (p.readerTypePF _ hp)) ih

theorem stableBotValue (op : Op) (R : Candidate) (e : List Value) :
    Stable op R R (outerClosure stBot e) := by
  refine ⟨_,_,rfl,?_⟩
  intro u hu
  apply evalApp (evalVar rfl hu)
  apply evalLam
  intro r hr
  exact evalVar rfl hr

theorem stableJValue (op : Op) (R A : Candidate) (e : List Value) :
    Stable op R (J op R A) (outerClosure stJ e) := by
  refine ⟨_,_,rfl,?_⟩
  intro u hu
  apply evalLam
  intro k hk
  apply evalApp (evalVar rfl hu)
  apply evalLam
  intro q hq
  exact evalApp (evalVar rfl hq) (evalVar rfl hk)

theorem stableArrowValue (op : Op) (R A B : Candidate) (e : List Value) (s : Value)
    (hs : Stable op R B s) :
    Stable op R (Arr op A B) (arrowClosure s e) := by
  refine ⟨_,_,rfl,?_⟩
  intro u hu
  apply evalLam
  intro a ha
  apply evalApp (evalVar rfl hs)
  apply evalLam
  intro k hk
  apply evalApp (evalVar rfl hu)
  apply evalLam
  intro f hf
  exact evalApp (evalVar rfl hk) (evalApp (evalVar rfl hf) (evalVar rfl ha))

theorem stableNumValue (op : Op) (R : Candidate) (F : Nat → Candidate)
    (e : List Value) (s : Value) (hs : StableAll op R F s) :
    Stable op R (NumAll op F) (arrowClosure s e) := by
  refine ⟨_,_,rfl,?_⟩
  intro u hu
  apply evalNumLam
  intro a
  apply evalApp (evalVar rfl (hs a))
  apply evalLam
  intro k hk
  apply evalApp (evalVar rfl hu)
  apply evalLam
  intro f hf
  exact evalApp (evalVar rfl hk) (evalNumApp (evalVar rfl hf) (.var rfl))

/-- Unlike mere pointwise stability, the value of the generated term
works for all numerical valuations at once. This is needed at
quantifier and leastness rules. -/
theorem Formula.stabilityValueReal (op : Op) (R : Candidate) (base : AtomReal)
    (e : List Value) (p : Formula) : ∀ ν,
      Stable op R (p.real op R (fun i xs => J op R (base i xs)) ν) (p.stabilityValue e) := by
  induction p with
  | atom i xs =>
    intro ν
    exact stableJValue op R _ e
  | bot => intro ν; exact stableBotValue op R e
  | imp p q ip iq =>
    intro ν
    exact stableArrowValue op R _ _ e _ (iq ν)
  | all p ih =>
    intro ν
    exact stableNumValue op R _ e _ (fun n => ih (numExtend n ν))

theorem Formula.stabilityReal (op : Op) (R : Candidate) (base : AtomReal)
    (ν : Nat → Nat) (e : List Value) (p : Formula) :
    RealComp op (Stable op R (p.real op R (fun i xs => J op R (base i xs)) ν))
      p.stabilityTerm e :=
  ⟨p.stabilityValue e,p.stabilityEval op e,p.stabilityValueReal op R base e ν⟩

#print axioms Formula.stabilityTyped
#print axioms Formula.stabilityValueReal
#print axioms Formula.stabilityReal

end ParameterFreeReaders.ObjectID
