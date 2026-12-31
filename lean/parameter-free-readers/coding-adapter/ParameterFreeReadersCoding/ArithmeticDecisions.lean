import ParameterFreeReaders.ArithmeticTruth
import ParameterFreeReadersCoding.ChronologicalSimulation
import ParameterFreeReadersCoding.FiniteIDCompiler

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Code RowRealizability

def legal2 : PR 2 := one Buchholz.legalPR (.proj 0)
def first2 : PR 2 := Buchholz.three Buchholz.firstGeneratorPR
  (one first (.proj 0)) (one second (.proj 0)) (.proj 1)
def succGraphPR : PR 2 := eqIf (inc (.proj 0)) (.proj 1) (inc .zero) .zero
def pairPR : PR 2 := pair (.proj 0) (.proj 1)

def arithmeticRoster : List (PR 2) :=
  [legal2,Buchholz.OPR,first2,Buchholz.comparePR,succGraphPR,pairPR]

theorem legal2Exact (t a : Nat) :
    test legal2 t a=unary Buchholz.legalPR t := by
  unfold legal2 test unary
  rw [runOne]
  rfl

theorem first2Exact (t i u : Nat) :
    test first2 (Aperture.Batch.encode t i) u=Buchholz.eval3 Buchholz.firstGeneratorPR t i u := by
  unfold first2 test
  simp only [Buchholz.runThree,runOne,runFirst,runSecond]
  change Buchholz.eval3 Buchholz.firstGeneratorPR
    (Aperture.Batch.decode (Aperture.Batch.encode t i)).1
    (Aperture.Batch.decode (Aperture.Batch.encode t i)).2 u=_
  rw [Aperture.Batch.decoded]

theorem succGraphPRExact (x y : Nat) : test succGraphPR x y=(if y=x+1 then 1 else 0) := by
  unfold succGraphPR test
  simp only [runEq,runInc]
  change (if x+1=y then 1 else 0)=(if y=x+1 then 1 else 0)
  by_cases h : y=x+1
  · simp [h]
  · simp [h,show x+1≠y by omega]

theorem pairPRExact (x y : Nat) :
    test pairPR x y=Aperture.Batch.encode x y := by
  unfold pairPR test
  rw [runPair]
  rfl

theorem legalPRBit (t : Nat) : unary Buchholz.legalPR t=0 ∨ unary Buchholz.legalPR t=1 := by
  classical
  unfold Buchholz.legalPR unary
  simp only [runTwo,runOne]
  change test Buchholz.legalBody t (unary (Buchholz.tablePR Buchholz.legalBody) t)=0 ∨
    test Buchholz.legalBody t (unary (Buchholz.tablePR Buchholz.legalBody) t)=1
  rw [Buchholz.tableEval,Buchholz.legalTableExact]
  by_cases h : Buchholz.Legal (Buchholz.uncode t) <;> simp [h]

inductive AtomPlan where
  | legal (t : Argument)
  | o (i t : Argument)
  | first (i t u : Argument)
  | lt (u t : Argument)
  | succ (x y : Argument)
  | unsupported

def atomPlan : Nat → List Argument → AtomPlan
  | 0,[t] => .legal t
  | 0,[x,y] => .succ x y
  | 1,[i,t] => .o i t
  | 2,[i,t,u] => .first i t u
  | 3,[u,t] => .lt u t
  | _,_ => .unsupported

def AtomPlan.args : AtomPlan → List Argument
  | .legal t => [t]
  | .o i t => [i,t]
  | .first i t u => [i,t,u]
  | .lt u t => [u,t]
  | .succ x y => [x,y]
  | .unsupported => []

theorem atomPlanArgs (s : Nat) (xs : List Argument) :
    ∀ a∈(atomPlan s xs).args, a∈xs := by
  fun_cases atomPlan s xs <;> simp [AtomPlan.args]

def AtomPlan.value (ν : Nat → Nat) : AtomPlan → Nat
  | .legal t => unary Buchholz.legalPR (argNat ν t)
  | .o i t => test Buchholz.OPR (argNat ν i) (argNat ν t)
  | .first i t u => Buchholz.eval3 Buchholz.firstGeneratorPR (argNat ν t) (argNat ν i) (argNat ν u)
  | .lt u t => test Buchholz.comparePR (argNat ν u) (argNat ν t)
  | .succ x y => test succGraphPR (argNat ν x) (argNat ν y)
  | .unsupported => 0

theorem AtomPlan.bit (a : AtomPlan) (ν : Nat → Nat) : a.value ν=0 ∨ a.value ν=1 := by
  classical
  cases a with
  | legal t => exact legalPRBit _
  | o i t => simp only [AtomPlan.value,Buchholz.OPRExact]; split <;> simp
  | first i t u => simp only [AtomPlan.value,Buchholz.firstGeneratorPRExact]; split <;> simp
  | lt u t => simp only [AtomPlan.value,Buchholz.comparePRExact]; cases Buchholz.beforeCode (argNat ν u) (argNat ν t) <;> simp
  | succ x y => simp only [AtomPlan.value,succGraphPRExact]; split <;> simp
  | unsupported => exact Or.inl rfl

theorem atomPlanTruth (s : Nat) (xs : List Argument) (ν : Nat → Nat) :
    arithmeticTruth s (xs.map (argNat ν)) ↔ (atomPlan s xs).value ν=1 := by
  fun_cases atomPlan s xs
  · rfl
  · simp [arithmeticTruth,AtomPlan.value,succGraphPRExact]
  · rfl
  · rfl
  · rfl
  · simp only [AtomPlan.value]
    -- Unsupported arities and names are false in the stated arithmetic base.
    unfold arithmeticTruth arithmeticModel
    split <;> simp_all [List.map_eq_cons_iff]
    all_goals
      try split <;> simp_all [List.map_eq_cons_iff]
    case h_1 =>
      rename_i he h1 h2
      obtain ⟨a,l,rfl,_,b,rfl,_⟩ := he
      exact False.elim (h2 a b rfl)
    case h_2 =>
      rename_i he hn
      obtain ⟨a,l,rfl,_,b,rfl,_⟩ := he
      exact False.elim (hn a b rfl)
    case h_3 =>
      rename_i he hn
      obtain ⟨a,l,rfl,_,b,l',rfl,_,c,rfl,_⟩ := he
      exact False.elim (hn a b c rfl)
    case h_4 =>
      rename_i he hn
      obtain ⟨a,l,rfl,_,b,rfl,_⟩ := he
      exact False.elim (hn a b rfl)

def argTerm (ρ : Nat → Nat) : Argument → Term
  | .var i => .var (ρ i)
  | .lit n => .num n

theorem argTermTyped {m ρ Γ a} (h : NumTypedEnv ρ Γ a.vars) :
    LevelTyped m Γ (argTerm ρ a) .nat := by
  cases a with
  | var i => exact .var (h i (by simp [Argument.vars])) (natAtLevel m)
  | lit => exact .num

theorem argTermEval {op ρ ν E a} (h : NumRealEnv ρ ν E a.vars) :
    Eval op (argTerm ρ a) E ( .num (argNat ν a)) := by
  cases a with
  | var i => exact .var (h i (by simp [Argument.vars]))
  | lit => exact .num

def AtomPlan.term (offset : Nat) (ρ : Nat → Nat) : AtomPlan → Term
  | .legal t => .prim offset (argTerm ρ t) (.num 0)
  | .o i t => .prim (offset+1) (argTerm ρ i) (argTerm ρ t)
  | .first i t u => .prim (offset+2) (.prim (offset+5) (argTerm ρ t) (argTerm ρ i)) (argTerm ρ u)
  | .lt u t => .prim (offset+3) (argTerm ρ u) (argTerm ρ t)
  | .succ x y => .prim (offset+4) (argTerm ρ x) (argTerm ρ y)
  | .unsupported => .num 0

theorem AtomPlan.typed (plan : AtomPlan) (offset : Nat) (ρ : Nat → Nat) (Γ : List Ty)
    (h : NumTypedEnv ρ Γ (plan.args.flatMap Argument.vars)) :
    LevelTyped 0 Γ (plan.term offset ρ) .nat := by
  have ha (a : Argument) (ha : a∈plan.args) : LevelTyped 0 Γ (argTerm ρ a) .nat :=
    argTermTyped (fun i hi => h i (List.mem_flatMap.mpr ⟨a,ha,hi⟩))
  cases plan with
  | legal t => exact .prim (ha t (by simp [AtomPlan.args])) .num
  | o i t => exact .prim (ha i (by simp [AtomPlan.args])) (ha t (by simp [AtomPlan.args]))
  | first i t u =>
    exact .prim (.prim (ha t (by simp [AtomPlan.args])) (ha i (by simp [AtomPlan.args])))
      (ha u (by simp [AtomPlan.args]))
  | lt u t => exact .prim (ha u (by simp [AtomPlan.args])) (ha t (by simp [AtomPlan.args]))
  | succ x y => exact .prim (ha x (by simp [AtomPlan.args])) (ha y (by simp [AtomPlan.args]))
  | unsupported => exact .num

def ArithmeticDispatch (op : Op) (offset : Nat) : Prop :=
  ∀ j, j<6 → ∀ a b, op (offset+j) a b=((arithmeticRoster[j]?).map (fun p => test p a b)).getD 0

theorem AtomPlan.eval (plan : AtomPlan) {op : Op} {offset : Nat} (hd : ArithmeticDispatch op offset)
    (ρ ν : Nat → Nat) (E : List Value) (h : NumRealEnv ρ ν E (plan.args.flatMap Argument.vars)) :
    Eval op (plan.term offset ρ) E (.num (plan.value ν)) := by
  have ha (a : Argument) (ha : a∈plan.args) : Eval op (argTerm ρ a) E (.num (argNat ν a)) :=
    argTermEval (fun i hi => h i (List.mem_flatMap.mpr ⟨a,ha,hi⟩))
  have eq0 (a b : Nat) : op offset a b=unary Buchholz.legalPR a := by
    have h := hd 0 (by decide) a b; simp [arithmeticRoster,legal2Exact] at h; exact h
  have eq1 (a b) : op (offset+1) a b=test Buchholz.OPR a b := hd 1 (by decide) a b
  have eq2 (a i b) : op (offset+2) (Aperture.Batch.encode a i) b=Buchholz.eval3 Buchholz.firstGeneratorPR a i b := by
    rw [hd 2 (by decide)]; exact first2Exact a i b
  have eq3 (a b) : op (offset+3) a b=test Buchholz.comparePR a b := hd 3 (by decide) a b
  have eq4 (a b) : op (offset+4) a b=test succGraphPR a b := hd 4 (by decide) a b
  have eq5 (a b) : op (offset+5) a b=Aperture.Batch.encode a b := by rw [hd 5 (by decide)]; exact pairPRExact a b
  cases plan with
  | legal t =>
    change Eval op _ E (.num (unary Buchholz.legalPR (argNat ν t)))
    rw [←eq0 (argNat ν t) 0]
    exact .prim (ha t (by simp [AtomPlan.args])) .num
  | o i t =>
    change Eval op _ E (.num (test Buchholz.OPR (argNat ν i) (argNat ν t)))
    rw [←eq1]
    exact .prim (ha i (by simp [AtomPlan.args])) (ha t (by simp [AtomPlan.args]))
  | first i t u =>
    change Eval op _ E (.num (Buchholz.eval3 Buchholz.firstGeneratorPR (argNat ν t) (argNat ν i) (argNat ν u)))
    rw [←eq2,←eq5]
    exact .prim (.prim (ha t (by simp [AtomPlan.args])) (ha i (by simp [AtomPlan.args])))
      (ha u (by simp [AtomPlan.args]))
  | lt u t =>
    change Eval op _ E (.num (test Buchholz.comparePR (argNat ν u) (argNat ν t)))
    rw [←eq3]
    exact .prim (ha u (by simp [AtomPlan.args])) (ha t (by simp [AtomPlan.args]))
  | succ x y =>
    change Eval op _ E (.num (test succGraphPR (argNat ν x) (argNat ν y)))
    rw [←eq4]
    exact .prim (ha x (by simp [AtomPlan.args])) (ha y (by simp [AtomPlan.args]))
  | unsupported => exact .num

def literalAtomDecision {op offset} (hd : ArithmeticDispatch op offset) :
    AtomDecision op arithmeticTruth where
  term := fun ρ s xs => (atomPlan s xs).term offset ρ
  typed := by
    intro ρ s xs Γ h
    apply AtomPlan.typed
    intro i hi
    obtain ⟨a,ha,hi⟩ := List.mem_flatMap.mp hi
    exact h i (List.mem_flatMap.mpr ⟨a,atomPlanArgs s xs a ha,hi⟩)
  trueEval := by
    intro ρ s xs E ν h ht
    have he := (atomPlanTruth s xs ν).mp ht
    rw [←he]
    apply AtomPlan.eval _ hd
    intro i hi
    obtain ⟨a,ha,hi⟩ := List.mem_flatMap.mp hi
    exact h i (List.mem_flatMap.mpr ⟨a,atomPlanArgs s xs a ha,hi⟩)
  falseEval := by
    intro ρ s xs E ν h ht
    have he : (atomPlan s xs).value ν=0 := by
      rcases (atomPlan s xs).bit ν with h|h
      · exact h
      · exact False.elim (ht ((atomPlanTruth s xs ν).mpr h))
    rw [←he]
    apply AtomPlan.eval _ hd
    intro i hi
    obtain ⟨a,ha,hi⟩ := List.mem_flatMap.mp hi
    exact h i (List.mem_flatMap.mpr ⟨a,atomPlanArgs s xs a ha,hi⟩)

#print axioms literalAtomDecision

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Code RowRealizability

theorem arithmeticDispatchAppend (source : List (PR 2)) :
    ArithmeticDispatch (Numeric.dispatch (Numeric.dispatcher (source++arithmeticRoster))) source.length := by
  intro j hj a b
  rw [Numeric.dispatcherExact,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem arithmeticDispatchAddressed (source : List (PR 2)) (p : PR 2)
    (g : Nat → Nat) (readCode : Nat) (hread : readCode<source.length) :
    ArithmeticDispatch (CPS.addressedOp (source++arithmeticRoster) p g readCode) source.length := by
  intro j hj a b
  have hn : source.length+j≠readCode := by omega
  unfold CPS.addressedOp
  simp only [hn,↓reduceIte]
  rw [CPS.dispatcherSource (source++arithmeticRoster) p (source.length+j) a b (by
    simp [arithmeticRoster]; omega)]
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

/-- A closed universal-QF arithmetic fact with a standard-model
truth proof. This is an operational realizer certificate, not a
certificate of PA derivability; the distinction is explicit. -/
structure UniversalArithmeticFact where
  formula : Formula
  universalQF : formula.universalQF
  closed : formula.vars=[]
  arithmeticOnly : AvoidFrom 0 formula
  trueInNat : ∀ ν, formulaTruth arithmeticTruth ν formula

def UniversalArithmeticFact.program {op offset} (hd : ArithmeticDispatch op offset)
    (f : UniversalArithmeticFact) : Term :=
  universalQFProgram (literalAtomDecision hd) id f.formula

theorem UniversalArithmeticFact.programLevelTyped {op offset} (hd : ArithmeticDispatch op offset)
    (f : UniversalArithmeticFact) (n : Nat) :
    LevelTyped n [] (f.program hd) (f.formula.readerType (rowAtomType arithmeticBaseTy n)) := by
  have eq : f.formula.readerType (rowAtomType arithmeticBaseTy n)=
      f.formula.readerType arithmeticAtomTy :=
    Formula.typeSymbolCongr f.arithmeticOnly (fun s hs =>
      rowAtomTypeStable arithmeticBaseTy (i:=0) (Nat.zero_le _) hs)
  rw [eq]
  exact ((closedUniversalQFReader (literalAtomDecision hd) (fun _ => True)
    f.formula f.universalQF f.closed f.trueInNat).1).mono (Nat.zero_le _)

theorem UniversalArithmeticFact.programReal {op offset} (hd : ArithmeticDispatch op offset)
    (f : UniversalArithmeticFact) (R : Candidate) (n : Nat) (ν : Nat → Nat) :
    RealComp op (f.formula.real op R (rowInterpretation op R arithmeticBase n) ν) (f.program hd) [] := by
  have eq : f.formula.real op R (rowInterpretation op R arithmeticBase n) ν=
      f.formula.real op R (arithmeticAtomReal op R arithmeticTruth) ν :=
    Formula.realSymbolCongr op R f.arithmeticOnly
      (fun s hs xs => rowInterpretationStable op R arithmeticBase (i:=0) (Nat.zero_le _) hs xs) ν
  rw [eq]
  exact (closedUniversalQFReader (literalAtomDecision hd) R f.formula f.universalQF f.closed f.trueInNat).2 ν

/-- Extend the checked finite row proof with explicitly identified
true numerical structural lemmas. Its compiler does not claim those
lemmas are PA theorems, but verifies their actual grade-zero programs. -/
inductive LinkedIDAxiom (n : Nat) where
  | id (ax : IDAxiom) (h : ax.admitted n)
  | arithmetic (fact : UniversalArithmeticFact)

def LinkedIDAxiom.formula {n} : LinkedIDAxiom n → Formula
  | .id ax _ => ax.formula
  | .arithmetic f => f.formula

def LinkedIDAxiom.program {n op offset} (hd : ArithmeticDispatch op offset)
    (succCode : Nat) : LinkedIDAxiom n → Term
  | .id ax _ => ax.program succCode
  | .arithmetic f => f.program hd

theorem LinkedIDAxiom.programLevelTyped {n op offset} (hd : ArithmeticDispatch op offset)
    (succCode : Nat) (a : LinkedIDAxiom n) :
    LevelTyped n [] (a.program hd succCode) (a.formula.readerType (rowAtomType arithmeticBaseTy n)) := by
  cases a with
  | id ax h => exact ax.programLevelTyped h succCode
  | arithmetic f => exact f.programLevelTyped hd n

theorem LinkedIDAxiom.programReal {n op offset} (hd : ArithmeticDispatch op offset)
    (succCode : Nat) (hcode : ∀ i, op succCode i 0=i+1) (a : LinkedIDAxiom n) (R : Candidate) (ν : Nat → Nat) :
    RealComp op (a.formula.real op R (rowInterpretation op R arithmeticBase n) ν) (a.program hd succCode) [] := by
  cases a with
  | id ax h => exact ax.programReal op R h succCode hcode ν
  | arithmetic f => exact f.programReal hd R n ν

structure RowArithmeticProof (n : Nat) (Q : Formula) where
  axioms : List (LinkedIDAxiom n)
  proof : Proof (axioms.map LinkedIDAxiom.formula) Q
  finiteVocabulary : ∀ f∈proof.formulas, AvoidFrom n f
  closedRuntime : proof.need=0

def RowArithmeticProof.compile {n Q op offset} (d : RowArithmeticProof n Q)
    (hd : ArithmeticDispatch op offset) (succCode : Nat) : Term :=
  d.proof.linked (d.axioms.map (LinkedIDAxiom.program hd succCode))

theorem RowArithmeticProof.compileLevelTyped {n Q op offset} (d : RowArithmeticProof n Q)
    (hd : ArithmeticDispatch op offset) (succCode : Nat) :
    LevelTyped n [] (d.compile hd succCode) (Q.readerType (rowAtomType arithmeticBaseTy n)) := by
  apply d.proof.linkedLevelTyped d.closedRuntime (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties n)
  induction d.axioms with
  | nil => trivial
  | cons a axs ih =>
    exact ⟨a.programLevelTyped hd succCode,ih⟩

theorem RowArithmeticProof.compileReal {n Q op offset} (d : RowArithmeticProof n Q)
    (hd : ArithmeticDispatch op offset) (succCode : Nat) (hcode : ∀ i, op succCode i 0=i+1) (R : Candidate) (ν : Nat → Nat) :
    RealComp op (Q.real op R (rowInterpretation op R arithmeticBase n) ν) (d.compile hd succCode) [] := by
  apply d.proof.linkedReal d.closedRuntime
  induction d.axioms with
  | nil => trivial
  | cons a axs ih =>
    exact ⟨a.programReal hd succCode hcode R ν,ih⟩

#print axioms UniversalArithmeticFact.programLevelTyped
#print axioms UniversalArithmeticFact.programReal
#print axioms RowArithmeticProof.compileLevelTyped
#print axioms RowArithmeticProof.compileReal

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge

theorem UniversalArithmeticFact.programCongr {op op' offset}
    (hd : ArithmeticDispatch op offset) (hd' : ArithmeticDispatch op' offset)
    (f : UniversalArithmeticFact) :
    f.program hd=f.program hd' :=
  universalQFProgramCongr (literalAtomDecision hd) (literalAtomDecision hd')
    (fun _ _ _ => rfl) f.formula id

theorem LinkedIDAxiom.programCongr {n op op' offset}
    (hd : ArithmeticDispatch op offset) (hd' : ArithmeticDispatch op' offset)
    (succCode : Nat) (a : LinkedIDAxiom n) :
    a.program hd succCode=a.program hd' succCode := by
  cases a with
  | id => rfl
  | arithmetic f => exact f.programCongr hd hd'

theorem RowArithmeticProof.compileCongr {n Q op op' offset}
    (hd : ArithmeticDispatch op offset) (hd' : ArithmeticDispatch op' offset)
    (succCode : Nat) (d : RowArithmeticProof n Q) :
    d.compile hd succCode=d.compile hd' succCode := by
  unfold RowArithmeticProof.compile
  congr 1
  apply List.map_congr_left
  intro a ha
  exact a.programCongr hd hd' succCode

/-- A concrete arithmetic structural fact used in the finite-cut
construction, with its actual universally quantified formula. -/
def compareIrreflFact : UniversalArithmeticFact where
  formula := .all (.imp (ltAtom (.var 0) (.var 0)) .bot)
  universalQF := ⟨True.intro,True.intro⟩
  closed := rfl
  arithmeticOnly := ⟨by decide,True.intro⟩
  trueInNat := by
    intro ν t h
    change test Buchholz.comparePR t t=1 at h
    exact Buchholz.irrefl _ ((Buchholz.comparePRTerm (Buchholz.uncode t) (Buchholz.uncode t)).mp
      (by simpa [Buchholz.code_uncode] using h))

theorem compareIrreflReader {op offset} (hd : ArithmeticDispatch op offset) :
    LevelTyped 0 [] (compareIrreflFact.program hd)
      (compareIrreflFact.formula.readerType (rowAtomType arithmeticBaseTy 0)) :=
  compareIrreflFact.programLevelTyped hd 0

#print axioms RowArithmeticProof.compileCongr
#print axioms compareIrreflReader

end ParameterFreeReaders.ObjectID
