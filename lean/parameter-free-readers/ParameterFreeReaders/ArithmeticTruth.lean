import ParameterFreeReaders.ProofLinking
import ParameterFreeReaders.ObjectIDSemantics

namespace ParameterFreeReaders.ObjectID
open RowReaders RowRealizability

abbrev ArithTruth := Nat → List Nat → Prop

def Argument.vars : Argument → List Nat
  | .var i => [i]
  | .lit _ => []

def Formula.vars : Formula → List Nat
  | .atom _ xs => xs.flatMap Argument.vars
  | .bot => []
  | .imp p q => p.vars++q.vars
  | .all p => (p.vars.filter (fun i => i≠0)).map (fun i => i-1)

def Formula.qf : Formula → Prop
  | .atom _ _ | .bot => True
  | .imp p q => p.qf ∧ q.qf
  | .all _ => False

def NumTypedEnv (ρ : Nat → Nat) (Γ : List Ty) (vs : List Nat) : Prop :=
  ∀ i∈vs, Γ[ρ i]?=some Ty.nat
def NumRealEnv (ρ ν : Nat → Nat) (E : List Value) (vs : List Nat) : Prop :=
  ∀ i∈vs, E[ρ i]?=some (.num (ν i))

theorem NumTypedEnv.prefix {ρ Γ vs} (h : NumTypedEnv ρ Γ vs) (Δ : List Ty) :
    NumTypedEnv (fun i => ρ i+Δ.length) (Δ++Γ) vs := by
  intro i hi
  change (Δ++_)[ρ i+Δ.length]?=_
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]
  exact h i hi

theorem NumRealEnv.prefix {ρ ν E vs} (h : NumRealEnv ρ ν E vs) (Δ : List Value) :
    NumRealEnv (fun i => ρ i+Δ.length) ν (Δ++E) vs := by
  intro i hi
  change (Δ++_)[ρ i+Δ.length]?=_
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel]
  exact h i hi

/-- Actual atomic numerical deciders, with finite variable demand,
exact operational evaluation, and grade-zero typing. A later concrete
signature supplies literal numerical PR programs to this interface. -/
structure AtomDecision (op : Op) (truth : ArithTruth) where
  term : (Nat → Nat) → Nat → List Argument → Term
  typed : ∀ ρ s xs Γ, NumTypedEnv ρ Γ (xs.flatMap Argument.vars) →
    LevelTyped 0 Γ (term ρ s xs) .nat
  trueEval : ∀ ρ s xs E ν, NumRealEnv ρ ν E (xs.flatMap Argument.vars) →
    truth s (xs.map (argNat ν)) → Eval op (term ρ s xs) E (.num 1)
  falseEval : ∀ ρ s xs E ν, NumRealEnv ρ ν E (xs.flatMap Argument.vars) →
    ¬truth s (xs.map (argNat ν)) → Eval op (term ρ s xs) E (.num 0)

/-- Conditional with explicitly scoped branch terms. The false
branch sees one extra numeral; the true branch sees three extra
private registers. This avoids any assumption of evaluation under
an implicit context-renaming relation. -/
def lazyChoose (cond yes no : Term) : Term :=
  .app (.recur cond (.lam no) (.lam (.lam (.lam yes)))) (.num 0)

theorem lazyChooseLevel {m Γ cond yes no A}
    (hc : LevelTyped m Γ cond .nat)
    (hn : LevelTyped m (.nat::Γ) no A)
    (hy : LevelTyped m (.nat::(.arr .nat A):: .nat::Γ) yes A) :
    LevelTyped m Γ (lazyChoose cond yes no) A := by
  let hN := natAtLevel m
  let hA := hy.atLevel
  let hT := arrowAtLevel hN hA
  exact .app (.recur hc (.lam hN hn) (.lam hN (.lam hT (.lam hN hy)))) .num

theorem lazyChooseZero {op e c y n v} (hc : Eval op c e (.num 0))
    (hn : Eval op n (.num 0::e) v) : Eval op (lazyChoose c y n) e v :=
  .app (.recur hc .lam .lam .zero) .num (.beta hn)

theorem lazyChooseOne {op e c y n v} (hc : Eval op c e (.num 1))
    (hy : Eval op y (.num 0::.lam n e::.num 0::e) v) :
    Eval op (lazyChoose c y n) e v :=
  .app (.recur hc .lam .lam (.succ (.beta .lam) (.beta .lam) .zero)) .num (.beta hy)

def arithmeticAtomTy : Nat → Ty := fun _ => J .nat
def arithmeticAtomReal (op : Op) (R : Candidate) (truth : ArithTruth) : AtomReal :=
  fun s xs => RowRealizability.J op R (fun v => v=.num 0 ∧ truth s xs)

def formulaTruth (truth : ArithTruth) (ν : Nat → Nat) (p : Formula) :=
  holds ⟨id,truth⟩ ν p

def qfDecide {op truth} (D : AtomDecision op truth) (ρ : Nat → Nat) : Formula → Term
  | .atom s xs => D.term ρ s xs
  | .bot => .num 0
  | .imp p q => lazyChoose (qfDecide D ρ p) (qfDecide D (fun i => ρ i+3) q) (.num 1)
  | .all _ => .num 0

theorem qfDecideTyped {op truth} (D : AtomDecision op truth) {m} (p : Formula)
    (hp : p.qf) (ρ : Nat → Nat) (Γ : List Ty) (h : NumTypedEnv ρ Γ p.vars) :
    LevelTyped m Γ (qfDecide D ρ p) .nat := by
  induction p generalizing ρ Γ with
  | atom s xs => exact (D.typed ρ s xs Γ h).mono (Nat.zero_le _)
  | bot => exact .num
  | imp p q ip iq =>
    apply lazyChooseLevel
    · exact ip hp.1 ρ Γ (fun i hi => h i (List.mem_append_left _ hi))
    · exact .num
    · exact iq hp.2 _ _ ((show NumTypedEnv ρ Γ q.vars from
        fun i hi => h i (List.mem_append_right _ hi)).prefix [.nat,.arr .nat .nat,.nat])
  | all p ih => exact False.elim hp

theorem qfDecideReal {op truth} (D : AtomDecision op truth) (p : Formula)
    (hp : p.qf) (ρ ν : Nat → Nat) (E : List Value) (h : NumRealEnv ρ ν E p.vars) :
    (formulaTruth truth ν p → Eval op (qfDecide D ρ p) E (.num 1)) ∧
      (¬formulaTruth truth ν p → Eval op (qfDecide D ρ p) E (.num 0)) := by
  classical
  induction p generalizing ρ ν E with
  | atom s xs => exact ⟨D.trueEval ρ s xs E ν h,D.falseEval ρ s xs E ν h⟩
  | bot => exact ⟨False.elim,fun _ => .num⟩
  | imp p q ip iq =>
    have hp' := ip hp.1 ρ ν E (fun i hi => h i (List.mem_append_left _ hi))
    have hq := show NumRealEnv ρ ν E q.vars from fun i hi => h i (List.mem_append_right _ hi)
    have hq' := iq hp.2 _ ν _ (hq.prefix [.num 0,.lam (.num 1) E,.num 0])
    constructor
    · intro htr
      by_cases ht : formulaTruth truth ν p
      · exact lazyChooseOne (hp'.1 ht) (hq'.1 (htr ht))
      · exact lazyChooseZero (hp'.2 ht) .num
    · intro htr
      have ht : formulaTruth truth ν p := by
        apply Classical.byContradiction
        intro hn
        exact htr (fun hp => False.elim (hn hp))
      have hqf : ¬formulaTruth truth ν q := fun hq => htr (fun _ => hq)
      exact lazyChooseOne (hp'.1 ht) (hq'.2 hqf)
  | all p ih => exact False.elim hp

mutual
def qfWitness {op truth} (D : AtomDecision op truth) (ρ : Nat → Nat) : Formula → Term
  | .atom _ _ => trueAtomTerm
  | .bot => .num 0
  | .imp p q => lazyChoose (qfDecide D ρ p)
      (.lam (qfWitness D (fun i => ρ i+4) q))
      (.lam (.app (exFalsoTerm q) (.app (qfRefute D (fun i => ρ i+2) p) (.var 0))))
  | .all _ => .num 0
def qfRefute {op truth} (D : AtomDecision op truth) (ρ : Nat → Nat) : Formula → Term
  | .atom _ _ => .lam (.app (.var 0) (.lam (.num 0)))
  | .bot => .lam (.var 0)
  | .imp p q => .lam (.app (qfRefute D (fun i => ρ i+1) q)
      (.app (.var 0) (qfWitness D (fun i => ρ i+1) p)))
  | .all _ => .num 0
end

theorem qfProofProgramsTyped {op truth} (D : AtomDecision op truth) {m} (p : Formula)
    (hp : p.qf) (ρ : Nat → Nat) (Γ : List Ty) (h : NumTypedEnv ρ Γ p.vars) :
    LevelTyped m Γ (qfWitness D ρ p) (p.readerType arithmeticAtomTy) ∧
    LevelTyped m Γ (qfRefute D ρ p) (.arr (p.readerType arithmeticAtomTy) .nat) := by
  let hn := natAtLevel m
  have ha : ∀ s, AtLevel m (arithmeticAtomTy s) := fun _ => J_atLevel hn
  induction p generalizing ρ Γ with
  | atom s xs =>
    constructor
    · exact (trueAtomLevelTyped m).closedInContext Γ
    · exact .lam (J_atLevel hn) (.app (.var rfl (J_atLevel hn)) (.lam hn .num))
  | bot => exact ⟨.num,.lam hn (.var rfl hn)⟩
  | imp p q ip iq =>
    have pL := p.readerTypeAtLevel arithmeticAtomTy ha
    have qL := q.readerTypeAtLevel arithmeticAtomTy ha
    have hP : NumTypedEnv ρ Γ p.vars := fun i hi => h i (List.mem_append_left _ hi)
    have hQ : NumTypedEnv ρ Γ q.vars := fun i hi => h i (List.mem_append_right _ hi)
    constructor
    · apply lazyChooseLevel (qfDecideTyped D p hp.1 ρ Γ hP)
      · apply LevelTyped.lam pL
        exact .app ((exFalsoLevelTyped (fun _ => .nat) (fun _ => hn) q).closedInContext _)
          (.app (ip hp.1 _ _ (hP.prefix [p.readerType arithmeticAtomTy,.nat])).2 (.var rfl pL))
      · apply LevelTyped.lam pL
        exact (iq hp.2 _ _ (hQ.prefix [p.readerType arithmeticAtomTy,.nat,
          .arr .nat (.arr (p.readerType arithmeticAtomTy) (q.readerType arithmeticAtomTy)),.nat])).1
    · apply LevelTyped.lam (arrowAtLevel pL qL)
      exact .app (iq hp.2 _ _ (hQ.prefix [.arr (p.readerType arithmeticAtomTy) (q.readerType arithmeticAtomTy)])).2
        (.app (.var rfl (arrowAtLevel pL qL))
          (ip hp.1 _ _ (hP.prefix [.arr (p.readerType arithmeticAtomTy) (q.readerType arithmeticAtomTy)])).1)
  | all p ih => exact False.elim hp

#print axioms qfDecideTyped
#print axioms qfDecideReal
#print axioms qfProofProgramsTyped

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowRealizability

theorem qfProofProgramsReal {op truth} (D : AtomDecision op truth) (R : Candidate)
    (p : Formula) (hp : p.qf) (ρ ν : Nat → Nat) (E : List Value)
    (h : NumRealEnv ρ ν E p.vars) :
    (formulaTruth truth ν p →
      RealComp op (p.real op R (arithmeticAtomReal op R truth) ν) (qfWitness D ρ p) E) ∧
    (¬formulaTruth truth ν p →
      RealComp op (Arr op (p.real op R (arithmeticAtomReal op R truth) ν) R) (qfRefute D ρ p) E) := by
  classical
  let A := arithmeticAtomReal op R truth
  induction p generalizing ρ ν E with
  | atom s xs =>
    constructor
    · intro ht
      exact trueAtomReal op R _ ⟨rfl,ht⟩ E
    · intro hf
      unfold qfRefute
      apply evalLam
      intro a ha
      apply evalApp (evalVar rfl ha)
      apply evalLam
      intro b hb
      exact False.elim (hf hb.2)
  | bot =>
    constructor
    · intro ht; exact False.elim ht
    · intro hf
      unfold qfRefute
      apply evalLam
      intro a ha
      exact evalVar rfl ha
  | imp p q ip iq =>
    have hP : NumRealEnv ρ ν E p.vars := fun i hi => h i (List.mem_append_left _ hi)
    have hQ : NumRealEnv ρ ν E q.vars := fun i hi => h i (List.mem_append_right _ hi)
    have hdec := qfDecideReal D p hp.1 ρ ν E hP
    constructor
    · intro ht
      unfold qfWitness
      by_cases hpt : formulaTruth truth ν p
      · let no := Term.lam (.app (exFalsoTerm q) (.app (qfRefute D (fun i => ρ i+2) p) (.var 0)))
        let E' := [.num 0,.lam no E,.num 0]++E
        have hq : formulaTruth truth ν q := ht hpt
        have hy : RealComp op (Arr op (p.real op R A ν) (q.real op R A ν))
            (.lam (qfWitness D (fun i => ρ i+4) q)) E' := by
          apply evalLam
          intro a ha
          exact (iq hp.2 _ ν _ (hQ.prefix [a,.num 0,.lam no E,.num 0])).1 hq
        obtain ⟨v,hv,hr⟩ := hy
        exact ⟨v,lazyChooseOne (hdec.1 hpt) hv,hr⟩
      · have hn : RealComp op (Arr op (p.real op R A ν) (q.real op R A ν))
            (.lam (.app (exFalsoTerm q) (.app (qfRefute D (fun i => ρ i+2) p) (.var 0))))
            (.num 0::E) := by
          apply evalLam
          intro a ha
          apply evalApp (exFalsoReal op R (fun s xs b => b=.num 0 ∧ truth s xs) ν q _)
          exact evalApp ((ip hp.1 _ ν _ (hP.prefix [a,.num 0])).2 hpt) (evalVar rfl ha)
        obtain ⟨v,hv,hr⟩ := hn
        exact ⟨v,lazyChooseZero (hdec.2 hpt) hv,hr⟩
    · intro hf
      have hpT : formulaTruth truth ν p := by
        apply Classical.byContradiction
        intro hn
        exact hf (fun h => False.elim (hn h))
      have hqF : ¬formulaTruth truth ν q := fun h => hf (fun _ => h)
      unfold qfRefute
      apply evalLam
      intro fn hfn
      apply evalApp ((iq hp.2 _ ν _ (hQ.prefix [fn])).2 hqF)
      exact evalApp (evalVar rfl hfn) ((ip hp.1 _ ν _ (hP.prefix [fn])).1 hpT)
  | all p ih => exact False.elim hp

#print axioms qfProofProgramsReal

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def liftNumMap (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => ρ i+1

theorem Formula.varsAll {p : Formula} {i : Nat} (h : i+1∈p.vars) :
    i∈(Formula.all p).vars := by
  apply List.mem_map.mpr
  exact ⟨i+1,List.mem_filter.mpr ⟨h,by simp⟩,by omega⟩

theorem NumTypedEnv.bind {ρ Γ p} (h : NumTypedEnv ρ Γ (Formula.all p).vars) :
    NumTypedEnv (liftNumMap ρ) (.nat::Γ) p.vars := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (Formula.varsAll hi)

theorem NumRealEnv.bind {ρ ν E p} (h : NumRealEnv ρ ν E (Formula.all p).vars) (n : Nat) :
    NumRealEnv (liftNumMap ρ) (numExtend n ν) (.num n::E) p.vars := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i => exact h i (Formula.varsAll hi)

def Formula.universalQF : Formula → Prop
  | .all p => p.universalQF
  | p => p.qf

def universalQFProgram {op truth} (D : AtomDecision op truth) (ρ : Nat → Nat) : Formula → Term
  | .all p => .lam (universalQFProgram D (liftNumMap ρ) p)
  | p => qfWitness D ρ p

theorem universalQFLevelTyped {op truth} (D : AtomDecision op truth) {m}
    (p : Formula) (hp : p.universalQF) (ρ : Nat → Nat) (Γ : List Ty)
    (he : NumTypedEnv ρ Γ p.vars) :
    LevelTyped m Γ (universalQFProgram D ρ p) (p.readerType arithmeticAtomTy) := by
  induction p generalizing ρ Γ with
  | atom | bot | imp =>
    exact (qfProofProgramsTyped D _ hp ρ Γ he).1
  | all p ih =>
    exact .lam (natAtLevel m) (ih hp _ _ he.bind)

theorem universalQFReal {op truth} (D : AtomDecision op truth) (R : Candidate)
    (p : Formula) (hp : p.universalQF) (ρ ν : Nat → Nat) (E : List Value)
    (he : NumRealEnv ρ ν E p.vars) (h : formulaTruth truth ν p) :
    RealComp op (p.real op R (arithmeticAtomReal op R truth) ν)
      (universalQFProgram D ρ p) E := by
  induction p generalizing ρ ν E with
  | atom | bot | imp =>
    exact (qfProofProgramsReal D R _ hp ρ ν E he).1 h
  | all p ih =>
    apply evalNumLam
    intro n
    exact ih hp _ _ _ (he.bind n) (h n)

/-- Every true closed universal QF arithmetic fact has an actual
grade-zero reader, uniformly compiled from its finite formula and
literal atomic deciders. No claim of PA provability is made. -/
theorem closedUniversalQFReader {op truth} (D : AtomDecision op truth) (R : Candidate)
    (p : Formula) (hp : p.universalQF) (hc : p.vars=[])
    (ht : ∀ ν, formulaTruth truth ν p) :
    LevelTyped 0 [] (universalQFProgram D id p) (p.readerType arithmeticAtomTy) ∧
    ∀ ν, RealComp op (p.real op R (arithmeticAtomReal op R truth) ν) (universalQFProgram D id p) [] := by
  constructor
  · apply universalQFLevelTyped D p hp
    intro i hi
    rw [hc] at hi
    cases hi
  · intro ν
    apply universalQFReal D R p hp
    · intro i hi; rw [hc] at hi; cases hi
    · exact ht ν

#print axioms universalQFLevelTyped
#print axioms universalQFReal
#print axioms closedUniversalQFReader

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID

/-- The compiled finite program depends only on the literal atom
program generator, not on its semantic correctness certificate or
the runtime operation at which that certificate is checked. -/
theorem qfDecideCongr {op op' truth truth'} (D : AtomDecision op truth) (D' : AtomDecision op' truth')
    (h : ∀ ρ s xs, D.term ρ s xs = D'.term ρ s xs) (p : Formula) (ρ : Nat → Nat) :
    qfDecide D ρ p=qfDecide D' ρ p := by
  induction p generalizing ρ with
  | atom s xs => exact h ρ s xs
  | bot | all => rfl
  | imp p q ip iq => simp [qfDecide,ip,iq]

theorem qfProgramsCongr {op op' truth truth'} (D : AtomDecision op truth) (D' : AtomDecision op' truth')
    (h : ∀ ρ s xs, D.term ρ s xs = D'.term ρ s xs) (p : Formula) (ρ : Nat → Nat) :
    qfWitness D ρ p=qfWitness D' ρ p ∧ qfRefute D ρ p=qfRefute D' ρ p := by
  induction p generalizing ρ with
  | atom | bot | all => exact ⟨rfl,rfl⟩
  | imp p q ip iq =>
    constructor
    · simp only [qfWitness]
      rw [qfDecideCongr D D' h, (iq _).1, (ip _).2]
    · simp only [qfRefute]
      rw [(ip _).1,(iq _).2]

theorem universalQFProgramCongr {op op' truth truth'} (D : AtomDecision op truth) (D' : AtomDecision op' truth')
    (h : ∀ ρ s xs, D.term ρ s xs=D'.term ρ s xs) (p : Formula) (ρ : Nat → Nat) :
    universalQFProgram D ρ p=universalQFProgram D' ρ p := by
  induction p generalizing ρ with
  | atom | bot | imp => exact (qfProgramsCongr D D' h _ _).1
  | all p ih => simp [universalQFProgram,ih]

#print axioms universalQFProgramCongr

end ParameterFreeReaders.ObjectID
