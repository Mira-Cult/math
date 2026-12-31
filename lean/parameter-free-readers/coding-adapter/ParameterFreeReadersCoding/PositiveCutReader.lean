import ParameterFreeReadersCoding.RNAllRows
import ParameterFreeReadersCoding.CutReader
import ParameterFreeReaders.FailureReadPlan

set_option maxRecDepth 6000
set_option maxHeartbeats 300000

namespace ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Code ObjectID RowReaders RowRealizability CPS

def positiveSource (m k : Nat) : List (PR 2) :=
  prefixSource++extendedRoster prefixOtherPR++
    [.zero,one (enumPR m k) (.proj 0),comparePR]

def positiveAddressedOp (m k : Nat) (g : Nat → Nat) : Op :=
  addressedOp (positiveSource m k) (presentationPR m k) g prefixLimit

def decodedStream (m k : Nat) (g : Nat → Nat) : Nat → Nat :=
  fun i => unary (enumPR m k) (g i)

def RawLT (a b : Nat) : Prop := test comparePR a b=1

theorem numericPrefixLength : (prefixSource++extendedRoster prefixOtherPR).length=prefixLimit := by
  simp [prefixLimit,extendedRoster,arithmeticRoster]

theorem positiveSourceLength (m k : Nat) : (positiveSource m k).length=prefixLimit+3 := by
  simp [positiveSource,prefixLimit,extendedRoster,arithmeticRoster]

theorem positivePrefixAgree (m k : Nat) (g : Nat → Nat) (c : Nat)
    (hc : c<prefixLimit) (a b : Nat) :
    positiveAddressedOp m k g c a b=prefixOp c a b := by
  unfold positiveAddressedOp addressedOp
  rw [ite_eq_right (by omega : c≠prefixLimit),dispatcherSource _ _ _ _ _ (by rw [positiveSourceLength]; omega)]
  unfold prefixOp
  rw [Numeric.dispatcherExact]
  unfold positiveSource
  rw [List.getElem?_append_left]
  simpa [prefixLimit,extendedRoster,arithmeticRoster] using hc

theorem positiveRead (m k : Nat) (g : Nat → Nat) (i : Nat) :
    positiveAddressedOp m k g prefixLimit i 0=g i := by simp [positiveAddressedOp,addressedOp]

theorem positiveDecode (m k : Nat) (g : Nat → Nat) (i : Nat) :
    positiveAddressedOp m k g (prefixLimit+1) i 0=unary (enumPR m k) i := by
  unfold positiveAddressedOp addressedOp
  rw [ite_eq_right (by omega : prefixLimit+1≠prefixLimit),dispatcherSource _ _ _ _ _ (by rw [positiveSourceLength]; omega)]
  unfold positiveSource
  rw [List.getElem?_append_right (by rw [numericPrefixLength]; omega),numericPrefixLength]
  have h : prefixLimit+1-prefixLimit=1 := by omega
  rw [h]
  change test (one (enumPR m k) (.proj 0)) i 0=unary (enumPR m k) i
  unfold test
  rw [runOne]
  rfl

theorem positiveCompare (m k : Nat) (g : Nat → Nat) (a b : Nat) :
    positiveAddressedOp m k g (prefixLimit+2) a b=test comparePR a b := by
  unfold positiveAddressedOp addressedOp
  rw [ite_eq_right (by omega : prefixLimit+2≠prefixLimit),dispatcherSource _ _ _ _ _ (by rw [positiveSourceLength]; omega)]
  unfold positiveSource
  rw [List.getElem?_append_right (by rw [numericPrefixLength]; omega),numericPrefixLength]
  have h : prefixLimit+2-prefixLimit=2 := by omega
  rw [h]
  rfl

theorem rawPresentation (m k : Nat) (g : Nat → Nat) (i j : Nat) :
    RawLT (decodedStream m k g i) (decodedStream m k g j) ↔ CutLT m k (g i) (g j) := by
  unfold RawLT CutLT
  rw [presentationExact]
  have h := comparePRTerm (uncode (decodedStream m k g i)) (uncode (decodedStream m k g j))
  rw [code_uncode,code_uncode] at h
  exact h

def oracleBase (m k : Nat) (g : Nat → Nat) : AtomReal :=
  fun s xs v => v=.num 0 ∧ s=rowSymbol m ∧
    match xs with
    | [i,t] => decodedStream m k g i=t
    | _ => False

def positiveModel (m k : Nat) (g : Nat → Nat) : PrefixModel :=
  ⟨positiveAddressedOp m k g,positivePrefixAgree m k g,oracleBase m k g⟩

def positivePredicate (m : Nat) : Formula :=
  .all (.imp (.atom (rowSymbol m) [.var 0,.var 1]) .bot)

def PositiveGuardTy : Ty := .arr (.arr (RowReaders.J .nat) (.arr (RowReaders.J .nat) .nat)) .nat

theorem rowBaseTypeAbove (arith : Nat → Ty) (m s : Nat) (h : rowSymbol m ≤ s) :
    rowBaseType arith m s=arith s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hn : s≠rowSymbol m := by unfold rowSymbol at h ⊢; omega
    simp only [rowBaseType,hn,↓reduceIte]
    exact ih (by unfold rowSymbol at h ⊢; omega)

theorem positivePredicateType (m : Nat) :
    (positivePredicate m).readerType (rowAtomType arithmeticBaseTy m)=FailureType := by
  unfold positivePredicate FailureType
  simp only [Formula.readerType,rowAtomType,rowBaseTypeAbove _ _ _ (Nat.le_refl _)]
  rfl

theorem positiveGuardType (m k : Nat) :
    (finiteCutFormula m k).readerType (rowAtomType arithmeticBaseTy m)=PositiveGuardTy := by
  rw [arithmeticTypeEq m _ (by simp [finiteCutFormula,Formula.conj,Formula.neg,legalAtom,ltAtom,AvoidFrom,rowSymbol])]
  rfl

theorem positiveOrderType (m : Nat) :
    orderTemplate.readerType (rowAtomType arithmeticBaseTy m)=RowReaders.J .nat := by
  rw [arithmeticTypeEq m _ (by decide)]
  rfl

def positiveGuardTerm : ParameterFreeReaders.Term :=
  .lam (app2 (.var 0) trueAtomTerm trueAtomTerm)

theorem positiveGuardLevel (m : Nat) : LevelTyped m [] positiveGuardTerm PositiveGuardTy := by
  let N := natAtLevel m
  let J := J_atLevel N
  let C := arrowAtLevel J (arrowAtLevel J N)
  exact .lam C (.app (.app (.var rfl C) ((trueAtomLevelTyped m).closedInContext _))
    ((trueAtomLevelTyped m).closedInContext _))

theorem positiveGuardAtLevel (m : Nat) : AtLevel m PositiveGuardTy := by
  let N := natAtLevel m
  let J := J_atLevel N
  exact arrowAtLevel (arrowAtLevel J (arrowAtLevel J N)) N

def PositiveR (m k : Nat) (g : Nat → Nat) :=
  FailureAnswer RawLT (decodedStream m k g)

def positiveGuardCandidate (m k : Nat) (g : Nat → Nat) (x : Nat) : Candidate :=
  unaryFamily (positiveAddressedOp m k g) (PositiveR m k g)
    (rowInterpretation (positiveAddressedOp m k g) (PositiveR m k g) (positiveModel m k g).base m)
    (finiteCutFormula m k) x

theorem positiveGuardReal (m k : Nat) (hk : 0<k) (g : Nat → Nat) (i : Nat) (E : List Value) :
    RealComp (positiveAddressedOp m k g) (positiveGuardCandidate m k g (decodedStream m k g i))
      positiveGuardTerm E := by
  let M := positiveModel m k g
  let R := PositiveR m k g
  let u := decodedStream m k g i
  unfold positiveGuardCandidate unaryFamily
  change RealComp M.op ((finiteCutFormula m k).real M.op R
    (rowInterpretation M.op R M.base m) (numExtend u (fun _ => 0))) positiveGuardTerm E
  unfold PrefixModel.base
  rw [M.signature.expandArithReal M.external R m (finiteCutFormula m k) (by simp [finiteCutFormula,Formula.conj,Formula.neg,legalAtom,ltAtom,AvoidFrom,rowSymbol])]
  have h := enumLegal m k (g i) hk
  have hA : M.signature.truth 0 [u] := (rowLegalTruth u).mpr h.1
  have hB : M.signature.truth 3 [u,code (D 0 (B m k))] := by
    apply (rowLTTruth _ _).mpr
    rw [uncode_code]
    exact h.2
  unfold finiteCutFormula Formula.conj Formula.neg Formula.real
  apply evalLam
  intro f hf
  exact evalApp (evalApp (evalVar rfl hf) (trueAtomReal M.op R _ ⟨rfl,hA⟩ _))
    (trueAtomReal M.op R _ ⟨rfl,hB⟩ _)

theorem positivePredicateReal (m k : Nat) (g : Nat → Nat) (v : Nat) (ν : Nat → Nat) :
    (positivePredicate m).real (positiveAddressedOp m k g) (PositiveR m k g)
      (rowInterpretation (positiveAddressedOp m k g) (PositiveR m k g) (positiveModel m k g).base m)
      (numExtend v ν) =
    FailurePredicate (positiveAddressedOp m k g) (PositiveR m k g) (decodedStream m k g) v := by
  let M := positiveModel m k g
  let R := PositiveR m k g
  unfold positivePredicate FailurePredicate
  simp only [Formula.real]
  congr 1
  funext i
  congr 1
  change J M.op R (rowBase M.op R M.base m (rowSymbol m) [i,v]) =
    J M.op R (fun a => a=.num 0 ∧ decodedStream m k g i=v)
  rw [rowBaseAbove M.op R M.base m _ (Nat.le_refl _) [i,v]]
  congr 1
  funext a
  unfold PrefixModel.base ExtendedArithmetic.expand
  rw [ite_eq_right (by unfold rowSymbol; omega : ¬rowSymbol m<4)]
  change (a=.num 0 ∧ rowSymbol m=rowSymbol m ∧ decodedStream m k g i=v) =
    (a=.num 0 ∧ decodedStream m k g i=v)
  simp
  
theorem positiveOrderReal (m k : Nat) (g : Nat → Nat) :
    binaryFamily (positiveAddressedOp m k g) (PositiveR m k g)
      (rowInterpretation (positiveAddressedOp m k g) (PositiveR m k g) (positiveModel m k g).base m)
      orderTemplate = RelationCandidate (positiveAddressedOp m k g) (PositiveR m k g) RawLT := by
  let M := positiveModel m k g
  let R := PositiveR m k g
  funext a b
  unfold binaryFamily
  change orderTemplate.real M.op R (rowInterpretation M.op R M.base m) _=_
  unfold PrefixModel.base
  rw [M.signature.expandArithReal M.external R m orderTemplate (orderAvoid 0)]
  rfl

def positiveTI (m k : Nat) (hm : 0<m) : ParameterFreeReaders.Term :=
  (finiteCutTIProgram m k hm (positivePredicate m)).term

theorem positiveTILevel (m k : Nat) (hm : 0<m) :
    LevelTyped m [] (positiveTI m k hm)
      (.arr (CReverse PositiveGuardTy (RowReaders.J .nat) FailureType)
        (.arr .nat (.arr PositiveGuardTy FailureType))) := by
  have h := finiteCutTIProgramLevel m k hm (positivePredicate m)
  change LevelTyped m [] (positiveTI m k hm)
    ((transfinite (finiteCutFormula m k) orderTemplate (positivePredicate m)).readerType
      (rowAtomType arithmeticBaseTy m)) at h
  simp only [transfinite,subset,Formula.readerType,Formula.progressTypeExact,
    positiveGuardType,positiveOrderType,positivePredicateType] at h
  exact h

theorem positiveTIReal (m k : Nat) (hm : 0<m) (g : Nat → Nat) :
    let op := positiveAddressedOp m k g
    let R := PositiveR m k g
    let B := positiveGuardCandidate m k g
    let F := FailurePredicate op R (decodedStream m k g)
    RealComp op (Arr op (CRev op B (RelationCandidate op R RawLT) F)
      (NumAll op (fun v => Arr op (B v) (F v)))) (positiveTI m k hm) [] := by
  dsimp only
  let M := positiveModel m k g
  let R := PositiveR m k g
  let A := rowInterpretation M.op R M.base m
  let ν : Nat → Nat := fun _ => 0
  have h := (finiteCutTIProgram m k hm (positivePredicate m)).real M R ν
  change RealComp M.op ((transfinite (finiteCutFormula m k) orderTemplate (positivePredicate m)).real M.op R A ν)
    (positiveTI m k hm) [] at h
  have hsc : (finiteCutFormula m k).scoped 1 := by
    apply scopedConj
    · change ∀ a∈[Argument.var 0], a.scoped 1
      simp [Argument.scoped]
    · change ∀ a∈[Argument.var 0,.lit (code (D 0 (B m k)))], a.scoped 1
      simp [Argument.scoped]
  have hL : binaryFamily M.op R A orderTemplate=RelationCandidate M.op R RawLT :=
    positiveOrderReal m k g
  have hB : ∀ v, (finiteCutFormula m k).real M.op R A (numExtend v ν)=positiveGuardCandidate m k g v :=
    fun v => unaryFamilyExact M.op R A hsc v ν
  have hP : ∀ v, (positivePredicate m).real M.op R A (numExtend v ν)=
      FailurePredicate M.op R (decodedStream m k g) v :=
    fun v => positivePredicateReal m k g v ν
  unfold transfinite subset at h
  simp only [Formula.real] at h
  rw [progressRealExact M.op R A hsc orderScoped,hL] at h
  simp only [hB,hP] at h
  exact h

def positiveReadPlan : ReadPlan := ReadPlan.decoded prefixLimit (prefixLimit+1)

def positiveAddressedReader (m k : Nat) (hm : 0<m) : ParameterFreeReaders.Term :=
  plannedFailureReader (positiveTI m k hm) positiveGuardTerm positiveReadPlan
    (prefixSource.length+6) (prefixLimit+2)

theorem positiveAddressedReaderLevel (m k : Nat) (hm : 0<m) :
    LevelTyped m [] (positiveAddressedReader m k hm) .nat :=
  plannedFailureReaderLevelTyped (positiveGuardAtLevel m) (positiveGuardLevel m) (positiveTILevel m k hm)

theorem positiveAddressedReaderCorrect (m k : Nat) (hm : 0<m) (hk : 0<k) (g : Nat → Nat) :
    ∃ i, Eval (positiveAddressedOp m k g) (positiveAddressedReader m k hm) [] (.num i) ∧
      ¬CutLT m k (g (i+1)) (g i) := by
  let M := positiveModel m k g
  obtain ⟨i,he,hn⟩ := plannedFailureReaderReal M.op RawLT (decodedStream m k g)
    (positiveGuardCandidate m k g) (positiveTI m k hm) positiveGuardTerm positiveReadPlan
    (prefixSource.length+6) (prefixLimit+2)
    (ReadPlan.decodedEval prefixLimit (prefixLimit+1) (positiveAddressedOp m k g) g (unary (enumPR m k)) (positiveRead m k g) (positiveDecode m k g))
    M.signature.succCorrect
    (fun a b h => (positiveCompare m k g a b).trans h)
    (fun a b h => by
      change positiveAddressedOp m k g (prefixLimit+2) a b=0
      rw [positiveCompare,comparePRExact]
      unfold RawLT at h
      rw [comparePRExact] at h
      cases hc : beforeCode a b <;> simp [hc] at h ⊢)
    (positiveGuardReal m k hk g) (positiveTIReal m k hm g)
  exact ⟨i,he,fun hp => hn ((rawPresentation m k g (i+1) i).mpr hp)⟩

def positiveReader (m k : Nat) (hm : 0<m) : ParameterFreeReaders.Term :=
  chronological (codesAt (positiveSource m k).length) prefixLimit (positiveAddressedReader m k hm)

def positiveReaderOp (m k : Nat) : Op :=
  Numeric.dispatch (combinedDispatcher (positiveSource m k) (presentationPR m k))

theorem positiveReaderLevel (m k : Nat) (hm : 0<m) :
    LevelTyped m [] (positiveReader m k hm) .nat :=
  chronologicalLevelTyped (positiveAddressedReaderLevel m k hm) _ _

theorem positiveReaderCorrect (m k : Nat) (hm : 0<m) (hk : 0<k) (g : Nat → Nat) :
    ∃ i r, FirstFailure (presentationPR m k) g i r ∧
      Stream.Eval (positiveReaderOp m k) g (positiveReader m k hm) [] 0 (.num i) r := by
  obtain ⟨i,he,hbad⟩ := positiveAddressedReaderCorrect m k hm hk g
  exact chronologicalCorrect (positiveSource m k) (presentationPR m k) g prefixLimit
    (positiveAddressedReader m k hm) i he hbad

#print axioms positiveReaderLevel
#print axioms positiveReaderCorrect

end ParameterFreeReaders.Buchholz
