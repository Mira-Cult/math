import ParameterFreeReaders.RowLevel
import ParameterFreeReadersCoding.LiteralRowCompiler

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def Argument.scoped (n : Nat) : Argument → Prop
  | .var i => i<n
  | .lit _ => True

def Formula.scoped (n : Nat) : Formula → Prop
  | .atom _ xs => ∀ a∈xs, a.scoped n
  | .bot => True
  | .imp p q => p.scoped n ∧ q.scoped n
  | .all p => p.scoped (n+1)

theorem Formula.realValuationCongr (op : Op) (R : Candidate) (A : AtomReal)
    {p : Formula} {n : Nat} (hp : p.scoped n) {ν μ : Nat → Nat}
    (he : ∀ i<n, ν i=μ i) : p.real op R A ν=p.real op R A μ := by
  induction p generalizing n ν μ with
  | atom i xs =>
    simp only [Formula.real]
    congr 1
    apply List.map_congr_left
    intro a ha
    cases a with
    | lit => rfl
    | var i => exact he i (hp _ ha)
  | bot => rfl
  | imp p q ip iq => simp only [Formula.real]; rw [ip hp.1 he,iq hp.2 he]
  | all p ih =>
    simp only [Formula.real]
    congr 1
    funext k
    apply ih hp
    intro j hj
    cases j with
    | zero => rfl
    | succ j => exact he j (by omega)

theorem Formula.realSymbolCongr (op : Op) (R : Candidate) {A A' : AtomReal}
    {p : Formula} {i : Nat} (hp : AvoidFrom i p)
    (he : ∀ j<rowSymbol i, ∀ xs, A j xs=A' j xs) (ν : Nat → Nat) :
    p.real op R A ν=p.real op R A' ν := by
  induction p generalizing ν with
  | atom j xs => exact he j hp _
  | bot => rfl
  | imp p q ip iq => simp only [Formula.real]; rw [ip hp.1 ν,iq hp.2 ν]
  | all p ih =>
    simp only [Formula.real]
    congr 1
    funext k
    exact ih hp _

theorem Formula.typeSymbolCongr {A A' : Nat → Ty} {p : Formula} {i : Nat}
    (hp : AvoidFrom i p) (he : ∀ j<rowSymbol i, A j=A' j) :
    p.readerType A=p.readerType A' := by
  induction p with
  | atom j => exact he j hp
  | bot => rfl
  | imp p q ip iq => simp only [Formula.readerType]; rw [ip hp.1,iq hp.2]
  | all p ih => exact congrArg (Ty.arr .nat) (ih hp)

theorem scopedConj {n p q} (hp : Formula.scoped n p) (hq : Formula.scoped n q) :
    (p.conj q).scoped n := ⟨⟨hp,hq,True.intro⟩,True.intro⟩

theorem priorRowsScoped (i : Nat) : (priorRows i).scoped 1 := by
  induction i with
  | zero => trivial
  | succ i ih =>
    apply scopedConj ih
    change (∀ a∈[Argument.lit i,.var 1,.var 0], a.scoped 2) ∧
      (∀ a∈[Argument.var 0], a.scoped 2)
    simp [Argument.scoped]

theorem guardScoped (i : Nat) : (guard i).scoped 1 := by
  apply scopedConj
  · change ∀ a∈[Argument.var 0],a.scoped 1
    simp [Argument.scoped]
  · apply scopedConj
    · change ∀ a∈[Argument.lit i,.var 0],a.scoped 1
      simp [Argument.scoped]
    · exact priorRowsScoped i

theorem orderScoped : orderTemplate.scoped 2 := by
  change ∀ a∈[Argument.var 0,.var 1],a.scoped 2
  simp [Argument.scoped]

theorem orderAvoid (i : Nat) : AvoidFrom i orderTemplate := by
  change 3<rowSymbol i
  unfold rowSymbol
  omega

def unaryFamily (op : Op) (R : Candidate) (A : AtomReal) (M : Formula) : Nat → Candidate :=
  fun v => M.real op R A (numExtend v (fun _ => 0))
def binaryFamily (op : Op) (R : Candidate) (A : AtomReal) (L : Formula) : Nat → Nat → Candidate :=
  fun u v => L.real op R A (numExtend u (numExtend v (fun _ => 0)))

theorem unaryFamilyExact (op : Op) (R : Candidate) (A : AtomReal)
    {M : Formula} (hs : M.scoped 1) (v : Nat) (ν : Nat → Nat) :
    M.real op R A (numExtend v ν)=unaryFamily op R A M v := by
  apply Formula.realValuationCongr op R A hs
  intro i hi
  have e : i=0 := by omega
  subst i; rfl

theorem binaryFamilyExact (op : Op) (R : Candidate) (A : AtomReal)
    {L : Formula} (hs : L.scoped 2) (u v : Nat) (ν : Nat → Nat) :
    L.real op R A (numExtend u (numExtend v ν))=binaryFamily op R A L u v := by
  apply Formula.realValuationCongr op R A hs
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    have e : i=0 := by omega
    subst i; rfl

theorem progressRealExact (op : Op) (R : Candidate) (A : AtomReal)
    {M L : Formula} (hm : M.scoped 1) (hl : L.scoped 2) (Q : Formula) (ν : Nat → Nat) :
    (progress M L Q).real op R A ν =
      CRev op (unaryFamily op R A M) (binaryFamily op R A L)
        (fun v => Q.real op R A (numExtend v ν)) := by
  unfold progress CRev
  simp only [Formula.real]
  congr 1
  funext v
  rw [unaryFamilyExact op R A hm v ν]
  congr 1
  congr 1
  unfold predecessors HRev
  simp only [Formula.real]
  congr 1
  funext u
  rw [binaryFamilyExact op R A hl u v ν]
  unfold underY
  rw [Formula.realRename,Formula.realRename]
  have he : numExtend u (numExtend v ν) ∘ liftRen Nat.succ = numExtend u ν := by
    funext i; cases i <;> rfl
  rw [he,unaryFamilyExact op R A hm u ν]

/-- A finite row bank installs exactly the next closed Church row,
using its literal arithmetical guard interpreted in the earlier bank.
No self-reference is used in that guard. The external base supplies
the ordinary arithmetic candidates. -/
def rowBase (op : Op) (R : Candidate) (arith : AtomReal) : Nat → AtomReal
  | 0 => arith
  | i+1 => fun s xs =>
      let previous := rowBase op R arith i
      let A := fun s xs => J op R (previous s xs)
      if s=rowSymbol i then
        match xs with
        | [v] => P op R (unaryFamily op R A (guard i)) (binaryFamily op R A orderTemplate) v
        | _ => fun _ => False
      else previous s xs

def rowInterpretation (op : Op) (R : Candidate) (arith : AtomReal) (n : Nat) : AtomReal :=
  fun s xs => J op R (rowBase op R arith n s xs)

theorem rowBaseStable (op : Op) (R : Candidate) (arith : AtomReal)
    {i n s : Nat} (hi : i≤n) (hs : s<rowSymbol i) (xs : List Nat) :
    rowBase op R arith n s xs=rowBase op R arith i s xs := by
  induction n with
  | zero =>
    have e : i=0 := by omega
    subst i; rfl
  | succ n ih =>
    by_cases e : i=n+1
    · subst i; rfl
    · have hne : s≠rowSymbol n := by unfold rowSymbol at hs ⊢; omega
      simp only [rowBase,hne,↓reduceIte]
      exact ih (by omega)

theorem rowInterpretationStable (op : Op) (R : Candidate) (arith : AtomReal)
    {i n s : Nat} (hi : i≤n) (hs : s<rowSymbol i) (xs : List Nat) :
    rowInterpretation op R arith n s xs=rowInterpretation op R arith i s xs :=
  congrArg (J op R) (rowBaseStable op R arith hi hs xs)

theorem rowGuardStable (op : Op) (R : Candidate) (arith : AtomReal)
    {i n : Nat} (hi : i≤n) (ν : Nat → Nat) :
    (guard i).real op R (rowInterpretation op R arith n) ν =
    (guard i).real op R (rowInterpretation op R arith i) ν :=
  Formula.realSymbolCongr op R (guardAvoid i) (fun _ hs xs => rowInterpretationStable op R arith hi hs xs) ν

theorem rowOrderStable (op : Op) (R : Candidate) (arith : AtomReal)
    {i n : Nat} (hi : i≤n) (ν : Nat → Nat) :
    orderTemplate.real op R (rowInterpretation op R arith n) ν =
    orderTemplate.real op R (rowInterpretation op R arith i) ν :=
  Formula.realSymbolCongr op R (orderAvoid i) (fun _ hs xs => rowInterpretationStable op R arith hi hs xs) ν

theorem rowInterpretationExact (op : Op) (R : Candidate) (arith : AtomReal)
    {i n : Nat} (hi : i<n) (v : Nat) :
    rowInterpretation op R arith n (rowSymbol i) [v] =
    W op R (unaryFamily op R (rowInterpretation op R arith n) (guard i))
      (binaryFamily op R (rowInterpretation op R arith n) orderTemplate) v := by
  rw [rowInterpretationStable op R arith (i:=i+1) (by omega) (by unfold rowSymbol; omega)]
  have b : unaryFamily op R (rowInterpretation op R arith n) (guard i)=
      unaryFamily op R (rowInterpretation op R arith i) (guard i) := by
    funext v
    exact rowGuardStable op R arith (by omega) _
  have l : binaryFamily op R (rowInterpretation op R arith n) orderTemplate=
      binaryFamily op R (rowInterpretation op R arith i) orderTemplate := by
    funext u v
    exact rowOrderStable op R arith (by omega) _
  rw [b,l]
  simp [rowInterpretation,rowBase,W] <;> rfl

#print axioms progressRealExact
#print axioms rowInterpretationExact

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowRealizability

theorem rowAtomFamilyExact (op : Op) (R : Candidate) (arith : AtomReal)
    {i n : Nat} (hi : i<n) (v : Nat) (ν : Nat → Nat) :
    (rowAtom i (.var 0)).real op R (rowInterpretation op R arith n) (numExtend v ν) =
      W op R (unaryFamily op R (rowInterpretation op R arith n) (guard i))
        (binaryFamily op R (rowInterpretation op R arith n) orderTemplate) v :=
  rowInterpretationExact op R arith hi v

/-- Actual literal row closure axiom, interpreted in any sufficiently
long finite row bank. Later rows cannot alter its guard or its type. -/
theorem literalClosureReal (op : Op) (R : Candidate) (arith : AtomReal)
    {i n : Nat} (hi : i<n) (ν : Nat → Nat) (E : List Value) :
    RealComp op ((progress (guard i) orderTemplate (rowAtom i (.var 0))).real
      op R (rowInterpretation op R arith n) ν) rowClosureTerm E := by
  rw [progressRealExact op R _ (guardScoped i) orderScoped]
  have h : (fun v => (rowAtom i (.var 0)).real op R (rowInterpretation op R arith n) (numExtend v ν)) =
      W op R (unaryFamily op R (rowInterpretation op R arith n) (guard i))
        (binaryFamily op R (rowInterpretation op R arith n) orderTemplate) := by
    funext v
    exact rowAtomFamilyExact op R arith hi v ν
  rw [h]
  exact rowClosureReal op R _ _ E

/-- The actual literal leastness schema for arbitrary formula Q.
Its stability map is compiled from Q's syntax, not supplied as an
additional semantic premise. Every valuation and finite row bank
satisfying the index bound is covered. -/
theorem literalLeastnessReal (op : Op) (R : Candidate) (arith : AtomReal)
    {i n : Nat} (hi : i<n) (Q : Formula) (ν : Nat → Nat) (E : List Value) :
    RealComp op ((leastness (guard i) orderTemplate (rowAtom i (.var 0)) Q).real
      op R (rowInterpretation op R arith n) ν) (rowLeastnessTerm Q.stabilityTerm) E := by
  unfold leastness
  simp only [Formula.real]
  rw [progressRealExact op R _ (guardScoped i) orderScoped]
  unfold subset
  simp only [Formula.real]
  let A := rowInterpretation op R arith n
  let B := unaryFamily op R A (guard i)
  let L := binaryFamily op R A orderTemplate
  let F := fun v => Q.real op R A (numExtend v ν)
  have h : (fun v => Arr op ((rowAtom i (.var 0)).real op R A (numExtend v ν)) (F v)) =
      fun v => Arr op (W op R B L v) (F v) := by
    funext v
    rw [rowAtomFamilyExact op R arith hi v ν]
  change RealComp op (Arr op (CRev op B L F) (NumAll op _)) _ _
  rw [h]
  apply rowLeastnessReal
  intro E'
  refine ⟨Q.stabilityValue E', Q.stabilityEval op E', ?_⟩
  intro u
  exact Q.stabilityValueReal op R (rowBase op R arith n) E' (numExtend u ν)

#print axioms literalClosureReal
#print axioms literalLeastnessReal

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowReaders

theorem Formula.readerTypeClosed (base : Nat → Ty) (hb : ∀ s, (base s).closedAt 0)
    (p : Formula) : (p.readerType base).closedAt 0 := by
  induction p with
  | atom s => exact hb s
  | bot => trivial
  | imp p q ip iq => exact ⟨ip,iq⟩
  | all p ih => exact ⟨True.intro,ih⟩

/-- The corresponding finite bank of genuine closed types. Arithmetic
atoms have arbitrary fixed closed base types, while each row's new
base type is the closed polymorphic Church accessibility interface. -/
def rowBaseType (arith : Nat → Ty) : Nat → Nat → Ty
  | 0 => arith
  | i+1 => fun s =>
      let previous := rowBaseType arith i
      let A := fun s => J (previous s)
      if s=rowSymbol i then
        P ((guard i).readerType A) (orderTemplate.readerType A)
      else previous s

def rowAtomType (arith : Nat → Ty) (n : Nat) : Nat → Ty :=
  fun s => J (rowBaseType arith n s)

theorem rowBaseTypeProperties (arith : Nat → Ty)
    (h : ∀ s, (arith s).closedAt 0 ∧ (arith s).parameterFree) (n : Nat) :
    ∀ s, (rowBaseType arith n s).closedAt 0 ∧ (rowBaseType arith n s).parameterFree := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro s
    by_cases e : s=rowSymbol n
    · subst s
      simp only [rowBaseType,↓reduceIte]
      let A := fun s => J (rowBaseType arith n s)
      have bc := Formula.readerTypeClosed A (fun s => J_closed (ih s).1) (guard n)
      have lc := Formula.readerTypeClosed A (fun s => J_closed (ih s).1) orderTemplate
      have bp := Formula.readerTypePF A (fun s => J_pf (ih s).2) (guard n)
      have lp := Formula.readerTypePF A (fun s => J_pf (ih s).2) orderTemplate
      exact ⟨P_closed bc lc,P_pf bc lc bp lp⟩
    · simp only [rowBaseType,e,↓reduceIte]
      exact ih s

theorem rowBaseTypeStable (arith : Nat → Ty) {i n s : Nat} (hi : i≤n)
    (hs : s<rowSymbol i) :
    rowBaseType arith n s=rowBaseType arith i s := by
  induction n with
  | zero =>
    have e : i=0 := by omega
    subst i; rfl
  | succ n ih =>
    by_cases e : i=n+1
    · subst i; rfl
    · have hne : s≠rowSymbol n := by unfold rowSymbol at hs ⊢; omega
      simp only [rowBaseType,hne,↓reduceIte]
      exact ih (by omega)

theorem rowAtomTypeStable (arith : Nat → Ty) {i n s : Nat} (hi : i≤n)
    (hs : s<rowSymbol i) :
    rowAtomType arith n s=rowAtomType arith i s :=
  congrArg J (rowBaseTypeStable arith hi hs)

theorem rowAtomTypeExact (arith : Nat → Ty) {i n : Nat} (hi : i<n) :
    rowAtomType arith n (rowSymbol i) =
      W ((guard i).readerType (rowAtomType arith n))
        (orderTemplate.readerType (rowAtomType arith n)) := by
  rw [rowAtomTypeStable arith (i:=i+1) (by omega) (by unfold rowSymbol; omega)]
  have b := Formula.typeSymbolCongr (guardAvoid i)
    (fun _ hs => rowAtomTypeStable arith (i:=i) (n:=n) (by omega) hs)
  have l := Formula.typeSymbolCongr (orderAvoid i)
    (fun _ hs => rowAtomTypeStable arith (i:=i) (n:=n) (by omega) hs)
  rw [b,l]
  simp [rowAtomType,rowBaseType,W] <;> rfl

theorem Formula.progressTypeExact (A : Nat → Ty) (M L Q : Formula) :
    (progress M L Q).readerType A =
      CReverse (M.readerType A) (L.readerType A) (Q.readerType A) := by
  simp only [progress,predecessors,Formula.readerType,underY,Formula.readerTypeRename,
    CReverse,HReverse]

theorem literalClosureTyped (arith : Nat → Ty)
    (h : ∀ s, (arith s).closedAt 0 ∧ (arith s).parameterFree) {i n : Nat} (hi : i<n) :
    Typed [] rowClosureTerm
      ((progress (guard i) orderTemplate (rowAtom i (.var 0))).readerType (rowAtomType arith n)) := by
  rw [Formula.progressTypeExact]
  change Typed [] rowClosureTerm (CReverse _ _ (rowAtomType arith n (rowSymbol i)))
  rw [rowAtomTypeExact arith hi]
  have h' := rowBaseTypeProperties arith h n
  let A := rowAtomType arith n
  exact rowClosureTyped ((guard i).readerTypeClosed A (fun s => J_closed (h' s).1))
    (orderTemplate.readerTypeClosed A (fun s => J_closed (h' s).1))
    ((guard i).readerTypePF A (fun s => J_pf (h' s).2))
    (orderTemplate.readerTypePF A (fun s => J_pf (h' s).2))

theorem literalLeastnessTyped (arith : Nat → Ty)
    (h : ∀ s, (arith s).closedAt 0 ∧ (arith s).parameterFree) {i n : Nat} (hi : i<n)
    (Q : Formula) :
    Typed [] (rowLeastnessTerm Q.stabilityTerm)
      ((leastness (guard i) orderTemplate (rowAtom i (.var 0)) Q).readerType (rowAtomType arith n)) := by
  unfold leastness
  simp only [Formula.readerType,Formula.progressTypeExact,subset]
  change Typed [] (rowLeastnessTerm Q.stabilityTerm)
    (.arr (CReverse _ _ _) (.arr .nat (.arr (rowAtomType arith n (rowSymbol i)) (Q.readerType _))))
  rw [rowAtomTypeExact arith hi]
  let A := rowAtomType arith n
  have h' := rowBaseTypeProperties arith h n
  exact rowLeastnessTyped ((guard i).readerTypeClosed A (fun s => J_closed (h' s).1))
    (orderTemplate.readerTypeClosed A (fun s => J_closed (h' s).1))
    ((guard i).readerTypePF A (fun s => J_pf (h' s).2))
    (orderTemplate.readerTypePF A (fun s => J_pf (h' s).2))
    (Q.readerTypePF A (fun s => J_pf (h' s).2))
    (Q.stabilityTyped (rowBaseType arith n) (fun s => (h' s).2))

/-- A literal finite proof-to-reader compiler for induction on one
actual row, including its two installed leastness instances. -/
def literalTIReader (i : Nat) (Q : Formula) : Term :=
  app2 (actualRowTIReader i Q) (rowLeastnessTerm ((rowAtom i (.var 0)).imp Q).stabilityTerm)
    (rowLeastnessTerm (guard i).stabilityTerm)

def literalTIStatement (i : Nat) (Q : Formula) : Formula :=
  .imp (progress (rowAtom i (.var 0)) orderTemplate Q) (subset (rowAtom i (.var 0)) Q)

theorem literalTIReaderTyped (arith : Nat → Ty)
    (h : ∀ s, (arith s).closedAt 0 ∧ (arith s).parameterFree) {i n : Nat} (hi : i<n)
    (Q : Formula) :
    Typed [] (literalTIReader i Q) ((literalTIStatement i Q).readerType (rowAtomType arith n)) := by
  let A := rowAtomType arith n
  exact .app (.app (actualRowTIReaderTyped i Q A
    (fun s => J_pf (rowBaseTypeProperties arith h n s).2))
    (literalLeastnessTyped arith h hi (.imp (rowAtom i (.var 0)) Q)))
    (literalLeastnessTyped arith h hi (guard i))

theorem literalTIReaderReal (op : Op) (R : Candidate) (arith : ObjectID.AtomReal)
    {i n : Nat} (hi : i<n) (Q : Formula) (ν : Nat → Nat) :
    RowRealizability.RealComp op ((literalTIStatement i Q).real op R (rowInterpretation op R arith n) ν)
      (literalTIReader i Q) [] := by
  exact RowRealizability.evalApp (RowRealizability.evalApp
    (actualRowTIReaderReal i Q op R (rowInterpretation op R arith n) ν)
    (literalLeastnessReal op R arith hi (.imp (rowAtom i (.var 0)) Q) ν []))
    (literalLeastnessReal op R arith hi (guard i) ν [])

#print axioms literalClosureTyped
#print axioms literalLeastnessTyped
#print axioms literalTIReaderTyped
#print axioms literalTIReaderReal

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open RowReaders

theorem Formula.readerTypeLevelLe {m} (atomTy : Nat → Ty)
    (h : ∀ s, (atomTy s).level≤m) (p : Formula) : (p.readerType atomTy).level≤m := by
  induction p with
  | atom s => exact h s
  | bot => exact Nat.zero_le m
  | imp p q ip iq => exact Nat.max_le.mpr ⟨ip,iq⟩
  | all p ih => exact Nat.max_le.mpr ⟨Nat.zero_le m,ih⟩

theorem J_level (A : Ty) : (J A).level=A.level := by simp [J,Ty.level]

theorem rowBaseTypeLevel (arith : Nat → Ty) (h : ∀ s, (arith s).level=0) (n : Nat) :
    ∀ s, (rowBaseType arith n s).level≤n := by
  induction n with
  | zero => intro s; exact Nat.le_of_eq (h s)
  | succ n ih =>
    intro s
    by_cases e : s=rowSymbol n
    · subst s
      simp only [rowBaseType,↓reduceIte,P_level]
      apply Nat.succ_le_succ
      apply Nat.max_le.mpr
      have hb : ∀ s, (J (rowBaseType arith n s)).level≤n := by
        intro s; rw [J_level]; exact ih s
      exact ⟨(guard n).readerTypeLevelLe _ hb,orderTemplate.readerTypeLevelLe _ hb⟩
    · simp only [rowBaseType,e,↓reduceIte]
      exact Nat.le_trans (ih s) (Nat.le_succ _)

theorem rowAtomTypeAtLevel (arith : Nat → Ty)
    (h : ∀ s, (arith s).closedAt 0 ∧ (arith s).parameterFree ∧ (arith s).level=0)
    (n s : Nat) : AtLevel n (rowAtomType arith n s) := by
  refine ⟨J_pf (rowBaseTypeProperties arith (fun s => ⟨(h s).1,(h s).2.1⟩) n s).2,?_⟩
  unfold rowAtomType
  rw [J_level]
  exact rowBaseTypeLevel arith (fun s => (h s).2.2) n s

theorem guardOrderLevel (arith : Nat → Ty) (h : ∀ s, (arith s).level=0)
    {i n : Nat} (hi : i<n) :
    max ((guard i).readerType (rowAtomType arith n)).level
      (orderTemplate.readerType (rowAtomType arith n)).level+1≤n := by
  have b := Formula.typeSymbolCongr (guardAvoid i)
    (fun _ hs => rowAtomTypeStable arith (i:=i) (n:=n) (by omega) hs)
  have l := Formula.typeSymbolCongr (orderAvoid i)
    (fun _ hs => rowAtomTypeStable arith (i:=i) (n:=n) (by omega) hs)
  rw [b,l]
  have h' : ∀ s, (rowAtomType arith i s).level≤i := by
    intro s; unfold rowAtomType; rw [J_level]; exact rowBaseTypeLevel arith h i s
  have hh := Nat.max_le.mpr ⟨(guard i).readerTypeLevelLe _ h', orderTemplate.readerTypeLevelLe _ h'⟩
  exact Nat.le_trans (Nat.succ_le_succ hh) hi

theorem literalClosureLevelTyped (arith : Nat → Ty)
    (h : ∀ s, (arith s).closedAt 0 ∧ (arith s).parameterFree ∧ (arith s).level=0)
    {i n : Nat} (hi : i<n) :
    LevelTyped n [] rowClosureTerm
      ((progress (guard i) orderTemplate (rowAtom i (.var 0))).readerType (rowAtomType arith n)) := by
  rw [Formula.progressTypeExact]
  change LevelTyped n [] rowClosureTerm (CReverse _ _ (rowAtomType arith n (rowSymbol i)))
  rw [rowAtomTypeExact arith hi]
  let A := rowAtomType arith n
  have hc := rowBaseTypeProperties arith (fun s => ⟨(h s).1,(h s).2.1⟩) n
  exact rowClosureLevelTyped ((guard i).readerTypeClosed A (fun s => J_closed (hc s).1))
    (orderTemplate.readerTypeClosed A (fun s => J_closed (hc s).1))
    ((guard i).readerTypeAtLevel A (rowAtomTypeAtLevel arith h n))
    (orderTemplate.readerTypeAtLevel A (rowAtomTypeAtLevel arith h n))
    (guardOrderLevel arith (fun s => (h s).2.2) hi)

theorem literalLeastnessLevelTyped (arith : Nat → Ty)
    (h : ∀ s, (arith s).closedAt 0 ∧ (arith s).parameterFree ∧ (arith s).level=0)
    {i n : Nat} (hi : i<n) (Q : Formula) :
    LevelTyped n [] (rowLeastnessTerm Q.stabilityTerm)
      ((leastness (guard i) orderTemplate (rowAtom i (.var 0)) Q).readerType (rowAtomType arith n)) := by
  unfold leastness
  simp only [Formula.readerType,Formula.progressTypeExact,subset]
  change LevelTyped n [] (rowLeastnessTerm Q.stabilityTerm)
    (.arr (CReverse _ _ _) (.arr .nat (.arr (rowAtomType arith n (rowSymbol i)) (Q.readerType _))))
  rw [rowAtomTypeExact arith hi]
  let A := rowAtomType arith n
  have hc := rowBaseTypeProperties arith (fun s => ⟨(h s).1,(h s).2.1⟩) n
  exact rowLeastnessLevelTyped ((guard i).readerTypeClosed A (fun s => J_closed (hc s).1))
    (orderTemplate.readerTypeClosed A (fun s => J_closed (hc s).1))
    ((guard i).readerTypeAtLevel A (rowAtomTypeAtLevel arith h n))
    (orderTemplate.readerTypeAtLevel A (rowAtomTypeAtLevel arith h n))
    (guardOrderLevel arith (fun s => (h s).2.2) hi)
    (Q.readerTypeAtLevel A (rowAtomTypeAtLevel arith h n))
    (Q.stabilityLevelTyped (rowBaseType arith n)
      (fun s => ⟨(hc s).2,rowBaseTypeLevel arith (fun s => (h s).2.2) n s⟩))

/-- The same literal row-TI compiler fits exactly n universal levels
for an n-row finite ID bank and level-zero arithmetic types. -/
theorem literalTIReaderLevelTyped (arith : Nat → Ty)
    (h : ∀ s, (arith s).closedAt 0 ∧ (arith s).parameterFree ∧ (arith s).level=0)
    {i n : Nat} (hi : i<n) (Q : Formula) :
    LevelTyped n [] (literalTIReader i Q)
      ((literalTIStatement i Q).readerType (rowAtomType arith n)) := by
  exact .app (.app ((actualRowTIProof i Q).compileClosedLevelTyped (actualRowTIProof_need i Q)
    (rowAtomType arith n) (rowAtomTypeAtLevel arith h n))
    (literalLeastnessLevelTyped arith h hi (.imp (rowAtom i (.var 0)) Q)))
    (literalLeastnessLevelTyped arith h hi (guard i))

#print axioms rowBaseTypeLevel
#print axioms literalClosureLevelTyped
#print axioms literalLeastnessLevelTyped
#print axioms literalTIReaderLevelTyped

end ParameterFreeReaders.ObjectID
