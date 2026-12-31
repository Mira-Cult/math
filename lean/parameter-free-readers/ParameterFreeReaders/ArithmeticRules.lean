import ParameterFreeReaders.LogicLevel

namespace ParameterFreeReaders.ObjectID
open RowReaders RowRealizability

/-- A standard relational presentation of full natural induction;
S(x,y) is the designated successor graph atom. The induction
predicate is an arbitrary object formula, including installed rows. -/
def succGraph (symbol : Nat) (x y : Argument) : Formula := .atom symbol [x,y]
def inductionStep (symbol : Nat) (Q : Formula) : Formula :=
  .all (.all (.imp (succGraph symbol (.var 1) (.var 0))
    (.imp Q.shift (underY Q))))
def inductionStatement (symbol : Nat) (Q : Formula) : Formula :=
  .imp (Q.atNumeral 0) (.imp (inductionStep symbol Q) (.all Q))

/-- Explicit source induction realizer. The closed proof of each
successor-graph instance is passed to the actual step. -/
def inductionTerm (succCode : Nat) (succProof : Term) : Term :=
  .lam (.lam (.lam (.recur (.var 0) (.var 2)
    (.lam (.lam (.app (app3 (.var 3) (.var 1)
      (.prim succCode (.var 1) (.num 0)) succProof) (.var 0)))))))

def IndStepTy (S A : Ty) : Ty := .arr .nat (.arr .nat (.arr S (.arr A A)))

theorem inductionLevelTyped {m S A succCode succProof}
    (hs : AtLevel m S) (ha : AtLevel m A)
    (hp : LevelTyped m [] succProof S) :
    LevelTyped m [] (inductionTerm succCode succProof)
      (.arr A (.arr (IndStepTy S A) (.arr .nat A))) := by
  let hn := natAtLevel m
  have hstep : AtLevel m (IndStepTy S A) :=
    arrowAtLevel hn (arrowAtLevel hn (arrowAtLevel hs (arrowAtLevel ha ha)))
  let Γ := [.nat,IndStepTy S A,A]
  let Γ' := A::.nat::Γ
  have stept : LevelTyped m Γ'
    (.app (app3 (.var 3) (.var 1) (.prim succCode (.var 1) (.num 0)) succProof) (.var 0)) A :=
    .app (.app (.app (.app (.var rfl hstep) (.var rfl hn)) (.prim (.var rfl hn) .num))
      (hp.closedInContext Γ')) (.var rfl ha)
  exact .lam ha (.lam hstep (.lam hn
    (.recur (.var rfl hn) (.var rfl ha) (.lam hn (.lam ha stept)))))

def IndStep (op : Op) (S : Nat → Nat → Candidate) (F : Nat → Candidate) : Candidate :=
  NumAll op (fun i => NumAll op (fun j => Arr op (S i j) (Arr op (F i) (F j))))

theorem inductionReal (op : Op) (S : Nat → Nat → Candidate) (F : Nat → Candidate)
    (succCode : Nat) (succProof : Term)
    (hcode : ∀ i, op succCode i 0=i+1)
    (hp : ∀ i E, RealComp op (S i (i+1)) succProof E)
    (E : List Value) :
    RealComp op (Arr op (F 0) (Arr op (IndStep op S F) (NumAll op F))) (inductionTerm succCode succProof) E := by
  unfold inductionTerm
  apply evalLam
  intro base hb
  apply evalLam
  intro step hs
  apply evalNumLam
  intro n
  let Γ := [.num n,step,base]++E
  let body := Term.app (app3 (.var 3) (.var 1) (.prim succCode (.var 1) (.num 0)) succProof) (.var 0)
  let f := Value.lam (.lam body) Γ
  have next (i : Nat) (a : Value) (ha : F i a) :
      ∃ b, Apply op (.lam body (.num i::Γ)) a b ∧ F (i+1) b := by
    let E' := a::.num i::Γ
    have hsuc : Eval op (.prim succCode (.var 1) (.num 0)) E' (.num (i+1)) := by
      rw [← hcode i]
      exact .prim (.var rfl) .num
    have h := evalApp (evalApp (evalNumApp (evalNumApp (evalVar (e:=E') (i:=3) rfl hs)
      (.var (i:=1) rfl)) hsuc) (hp i E')) (evalVar (e:=E') (i:=0) rfl ha)
    obtain ⟨b,hb,hr⟩ := h
    exact ⟨b,.beta hb,hr⟩
  have it : ∀ k i a, F i a → ∃ b, Iterate op f i k a b ∧ F (i+k) b := by
    intro k
    induction k with
    | zero => intro i a ha; exact ⟨a,.zero,ha⟩
    | succ k ih =>
      intro i a ha
      obtain ⟨b,hb,hr⟩ := next i a ha
      obtain ⟨c,hc,hw⟩ := ih (i+1) b hr
      exact ⟨c,.succ (.beta .lam) hb hc,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hw⟩
  obtain ⟨v,he,hv⟩ := it n 0 base hb
  exact ⟨v,.recur (.var rfl) (.var rfl) .lam he,by simpa using hv⟩

theorem inductionStepRealExact (op : Op) (R : Candidate) (A : AtomReal)
    (symbol : Nat) (Q : Formula) (ν : Nat → Nat) :
    (inductionStep symbol Q).real op R A ν =
      IndStep op (fun i j => A symbol [i,j]) (fun i => Q.real op R A (numExtend i ν)) := by
  simp only [inductionStep,IndStep,Formula.real,succGraph]
  congr 1
  funext i
  congr 1
  funext j
  unfold Formula.shift underY
  rw [Formula.realRename,Formula.realRename]
  have h1 : numExtend j (numExtend i ν) ∘ Nat.succ=numExtend i ν := rfl
  have h2 : numExtend j (numExtend i ν) ∘ liftRen Nat.succ=numExtend j ν := by
    funext k; cases k <;> rfl
  rw [h1,h2]
  rfl

theorem inductionStatementReal (op : Op) (R : Candidate) (A : AtomReal)
    (symbol : Nat) (Q : Formula) (ν : Nat → Nat)
    (succCode : Nat) (succProof : Term)
    (hcode : ∀ i, op succCode i 0=i+1)
    (hp : ∀ i E, RealComp op (A symbol [i,i+1]) succProof E)
    (E : List Value) :
    RealComp op ((inductionStatement symbol Q).real op R A ν)
      (inductionTerm succCode succProof) E := by
  simp only [inductionStatement,Formula.real,Q.realNumeral,inductionStepRealExact]
  exact inductionReal op (fun i j => A symbol [i,j]) (fun i => Q.real op R A (numExtend i ν)) succCode succProof hcode hp E

theorem inductionStatementLevelTyped {m} (A : Nat → Ty)
    (h : ∀ s, AtLevel m (A s)) (symbol : Nat) (Q : Formula)
    (succCode : Nat) (succProof : Term) (hp : LevelTyped m [] succProof (A symbol)) :
    LevelTyped m [] (inductionTerm succCode succProof) ((inductionStatement symbol Q).readerType A) := by
  simp only [inductionStatement,Formula.readerType,Formula.atNumeral,Formula.readerTypeSubst,
    inductionStep,succGraph,Formula.shift,underY,Formula.readerTypeRename]
  exact inductionLevelTyped (h symbol) (Q.readerTypeAtLevel A h) hp

#print axioms inductionStatementReal
#print axioms inductionStatementLevelTyped

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowReaders RowRealizability

def dneStatement (Q : Formula) : Formula := .imp (.imp (.imp Q .bot) .bot) Q

def exFalsoTerm (Q : Formula) : Term :=
  .lam (.app Q.stabilityTerm (.lam (.var 1)))

theorem dneLevelTyped {m} (baseTy : Nat → Ty) (h : ∀ s, AtLevel m (baseTy s)) (Q : Formula) :
    LevelTyped m [] Q.stabilityTerm ((dneStatement Q).readerType (fun i => J (baseTy i))) :=
  Q.stabilityLevelTyped baseTy h

theorem dneReal (op : Op) (R : Candidate) (base : AtomReal) (ν : Nat → Nat) (Q : Formula)
    (E : List Value) :
    RealComp op ((dneStatement Q).real op R (fun i xs => J op R (base i xs)) ν)
      Q.stabilityTerm E :=
  Q.stabilityReal op R base ν E

theorem exFalsoLevelTyped {m} (baseTy : Nat → Ty) (h : ∀ s, AtLevel m (baseTy s))
    (Q : Formula) :
    LevelTyped m [] (exFalsoTerm Q) ((Formula.imp .bot Q).readerType (fun i => J (baseTy i))) := by
  let A := Q.readerType (fun i => J (baseTy i))
  have ha := Q.readerTypeAtLevel (fun i => J (baseTy i)) (fun i => J_atLevel (h i))
  have hn := natAtLevel m
  exact .lam hn (.app ((Q.stabilityLevelTyped baseTy h).closedInContext _)
    (.lam (arrowAtLevel ha hn) (.var rfl hn)))

theorem exFalsoReal (op : Op) (R : Candidate) (base : AtomReal) (ν : Nat → Nat)
    (Q : Formula) (E : List Value) :
    RealComp op ((Formula.imp .bot Q).real op R (fun i xs => J op R (base i xs)) ν)
      (exFalsoTerm Q) E := by
  unfold exFalsoTerm Formula.real
  apply evalLam
  intro r hr
  apply evalApp (Q.stabilityReal op R base ν _)
  apply evalLam
  intro k hk
  exact evalVar rfl hr

/-- The arithmetic atom proof for a true relation applies its
continuation to the canonical numerical witness. -/
def trueAtomTerm : Term := .lam (.app (.var 0) (.num 0))
theorem trueAtomLevelTyped (m : Nat) : LevelTyped m [] trueAtomTerm (J .nat) := by
  have hn := natAtLevel m
  exact .lam (arrowAtLevel hn hn) (.app (.var rfl (arrowAtLevel hn hn)) .num)

theorem trueAtomReal (op : Op) (R A : Candidate) (ha : A (.num 0)) (E : List Value) :
    RealComp op (J op R A) trueAtomTerm E := by
  unfold trueAtomTerm
  apply evalLam
  intro k hk
  exact evalApp (evalVar rfl hk) ⟨_,.num,ha⟩

#print axioms dneLevelTyped
#print axioms dneReal
#print axioms exFalsoLevelTyped
#print axioms exFalsoReal

end ParameterFreeReaders.ObjectID
