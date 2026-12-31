import ParameterFreeReaders.ArithmeticSkolem
import ParameterFreeReadersCoding.WordArithmetic
import ParameterFreeReadersCoding.DomainOperations

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

def packedBinaryPredPR (f : PR 2) : PR 2 :=
  let w : PR 2 := .proj 0
  two f (hd w) (hd (tl w))

theorem packedBinaryPredExact (f : PR 2) (x y : Nat) :
    test (packedBinaryPredPR f) (pack [x,y]) 0=test f x y := by
  unfold packedBinaryPredPR test
  simp only [runTwo,runHd,runTl]
  change test f (Aperture.Batch.decode (pack [x,y]-1)).1
    (Aperture.Batch.decode ((Aperture.Batch.decode (pack [x,y]-1)).2-1)).1=_
  simp [pack,decoded]
  rfl

def packedTernaryGraphPR (f : PR 3) : PR 2 :=
  let w : PR 2 := .proj 0
  eqIf (Buchholz.three f (hd w) (hd (tl w)) (hd (tl (tl w))))
    (hd (tl (tl (tl w)))) (inc .zero) .zero

theorem packedTernaryGraphExact (f : PR 3) (a b c d : Nat) :
    test (packedTernaryGraphPR f) (pack [a,b,c,d]) 0=1 ↔ Buchholz.eval3 f a b c=d := by
  unfold packedTernaryGraphPR test
  simp only [runEq,Buchholz.runThree,runInc,runHd,runTl]
  change (if Buchholz.eval3 f (Aperture.Batch.decode (pack [a,b,c,d]-1)).1
    (Aperture.Batch.decode ((Aperture.Batch.decode (pack [a,b,c,d]-1)).2-1)).1
    (Aperture.Batch.decode ((Aperture.Batch.decode
      ((Aperture.Batch.decode (pack [a,b,c,d]-1)).2-1)).2-1)).1 =
    (Aperture.Batch.decode ((Aperture.Batch.decode ((Aperture.Batch.decode
      ((Aperture.Batch.decode (pack [a,b,c,d]-1)).2-1)).2-1)).2-1)).1 then 1 else 0)=1 ↔ _
  simp [pack,decoded]

def packedTernaryPredPR (f : PR 3) : PR 2 :=
  let w : PR 2 := .proj 0
  Buchholz.three f (hd w) (hd (tl w)) (hd (tl (tl w)))

theorem packedTernaryPredExact (f : PR 3) (x y z : Nat) :
    test (packedTernaryPredPR f) (pack [x,y,z]) 0=Buchholz.eval3 f x y z := by
  unfold packedTernaryPredPR test
  simp only [Buchholz.runThree,runHd,runTl]
  change Buchholz.eval3 f (Aperture.Batch.decode (pack [x,y,z]-1)).1
    (Aperture.Batch.decode ((Aperture.Batch.decode (pack [x,y,z]-1)).2-1)).1
    (Aperture.Batch.decode ((Aperture.Batch.decode
      ((Aperture.Batch.decode (pack [x,y,z]-1)).2-1)).2-1)).1=_
  simp [pack,decoded]

def prefixRoster : List (PR 2) :=
  [.zero,.zero,packedBinaryPredPR Buchholz.principalComparePR,
    packedBinaryGraphPR Buchholz.termAppendPR,packedBinaryGraphPR Buchholz.termRepeatPR,
    packedBinaryGraphPR Buchholz.termSplitPR,packedBinaryGraphPR Buchholz.appendOnePR,
    packedTernaryGraphPR Buchholz.prefixExtensionPR,packedTernaryPredPR Buchholz.extLEPR,packedTernaryGraphPR Buchholz.repeatPrefixPR,packedBinaryPredPR Buchholz.prefixPR,packedBinaryPredPR Buchholz.principalMemberPR,packedBinaryGraphPR pairPR,
    packedBinaryPredPR (ltIf (.proj 0) (.proj 1) (inc .zero) .zero),packedTernaryPredPR Buchholz.generatorPR]

def prefixOtherPR : PR 2 := Buchholz.three
  (Numeric.dispatcher prefixRoster) (.proj 0) (.proj 1) .zero

theorem prefixDispatch (tag w : Nat) :
    test prefixOtherPR tag w=((prefixRoster[tag]?).map (fun p => test p w 0)).getD 0 := by
  unfold prefixOtherPR test
  rw [Buchholz.runThree]
  change Numeric.dispatch (Numeric.dispatcher prefixRoster) tag w 0=_
  exact Numeric.dispatcherExact _ _ _ _

def prefixTruth := extTruth prefixOtherPR

theorem prefixTagged (tag : Nat) (args : List Nat) (hlen : 2≤args.length) (h : tag≠0) :
    prefixTruth 0 (tag::args) ↔ test prefixOtherPR tag (pack args)=1 := by
  unfold prefixTruth extTruth
  simp only [List.length_cons,List.headD_cons,List.tail_cons]
  have hs : True ∧ 3≤args.length+1 := ⟨True.intro,by omega⟩
  rw [ite_eq_left hs]
  unfold extendedCheckPR test
  simp only [runChoose,runEq,runTwo,runInc]
  change (if tag=0 then _ else if test prefixOtherPR tag (pack args)=1 then 1 else 0)=1 ↔ _
  rw [ite_eq_right h]
  simp
  rfl

theorem prefixPrincipalTruth (x y : Nat) :
    prefixTruth 0 [2,x,y] ↔ Buchholz.PBefore (Buchholz.principalDecode x) (Buchholz.principalDecode y) := by
  rw [prefixTagged _ _ (by simp) (by decide),prefixDispatch]
  change test (packedBinaryPredPR Buchholz.principalComparePR) (pack [x,y]) 0=1 ↔ _
  rw [packedBinaryPredExact,← Buchholz.codePrincipalDecode x,← Buchholz.codePrincipalDecode y,
    Buchholz.principalCompareExact,Buchholz.decodePrincipalCode,Buchholz.decodePrincipalCode]

theorem prefixAppendOneTruth (x a w : Nat) :
    prefixTruth 0 [6,x,a,w] ↔ test Buchholz.appendOnePR x a=w := by
  rw [prefixTagged _ _ (by simp) (by decide),prefixDispatch]
  change test (packedBinaryGraphPR Buchholz.appendOnePR) (pack [x,a,w]) 0=1 ↔ _
  exact packedBinaryGraphExact _ _ _ _

theorem prefixExtensionTruth (u b v z : Nat) :
    prefixTruth 0 [7,u,b,v,z] ↔ Buchholz.eval3 Buchholz.prefixExtensionPR u b v=z := by
  rw [prefixTagged _ _ (by simp) (by decide),prefixDispatch]
  change test (packedTernaryGraphPR Buchholz.prefixExtensionPR) (pack [u,b,v,z]) 0=1 ↔ _
  exact packedTernaryGraphExact _ _ _ _ _

#print axioms prefixPrincipalTruth
#print axioms prefixAppendOneTruth
#print axioms prefixExtensionTruth

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.Code Buchholz RowRealizability

/-- Matrix of the literal finite-word prefix-decomposition theorem.
Variable order is u,a,w,z,b,v (v is register zero). The graph
assumptions are all arithmetic and all witness computations are PR. -/
def prefixMatrix : Formula :=
  .imp (.atom 0 [.lit 6,.var 5,.var 4,.var 3])
    (.imp (ltAtom (.var 2) (.var 3))
      (.imp (.imp (ltAtom (.var 2) (.var 5)) .bot)
        (.imp (.imp (eqGraph 0 0 (.var 2) (.var 5)) .bot)
          ((Formula.atom 0 [.lit 2,.var 1,.var 4]).conj
            (.atom 0 [.lit 7,.var 5,.var 1,.var 0,.var 2])))))

def prefixExistence : Formula :=
  .all (.all (.all (.all (existsF (existsF prefixMatrix)))))

theorem prefixMatrixCorrect (ν : Nat → Nat)
    (hb : ν 1=test decomposeHeadPR (ν 5) (ν 2))
    (hv : ν 0=test decomposeTailPR (ν 5) (ν 2)) :
    formulaTruth prefixTruth ν prefixMatrix := by
  intro ha hl hn he hconj
  change prefixTruth 0 [6,ν 5,ν 4,ν 3] at ha
  change test comparePR (ν 2) (ν 3)=1 at hl
  change ¬test comparePR (ν 2) (ν 5)=1 at hn
  change ¬prefixTruth 0 [0,ν 2,ν 5] at he
  change (prefixTruth 0 [2,ν 1,ν 4] → ¬prefixTruth 0 [7,ν 5,ν 1,ν 0,ν 2]) at hconj
  -- The negative conjunction is introduced by refuting its implication.
  have ha' := (prefixAppendOneTruth _ _ _).mp ha
  let u := uncode (ν 5)
  let z := uncode (ν 2)
  let p := principalDecode (ν 4)
  have hwu : uncode (ν 3)=wordTerm (letters u++[p]) := by
    have hcode := appendOneExact u p
    simp only [u,p,code_uncode,codePrincipalDecode] at hcode
    rw [← ha',hcode,uncode_code]
  have hl' : LT z (wordTerm (letters u++[p])) := by
    rw [← hwu]
    exact (comparePRTerm (uncode (ν 2)) (uncode (ν 3))).mp (by simpa [code_uncode] using hl)
  have hn' : ¬LT z u := fun hh =>
    hn (by simpa [z,u,code_uncode] using (comparePRTerm z u).mpr hh)
  have he' : z≠u := by
    intro hh
    have heq := congrArg code hh
    have heq' : ν 2=ν 5 := by simpa [z,u,code_uncode] using heq
    exact he ((extTruthEq prefixOtherPR _ _).mpr heq')
  have h := decomposePrefix hl' hn' he'
  dsimp only at h
  simp only [z,u,code_uncode,← hb,← hv] at h
  have hprincipal : prefixTruth 0 [2,ν 1,ν 4] := (prefixPrincipalTruth _ _).mpr h.1
  have hext : prefixTruth 0 [7,ν 5,ν 1,ν 0,ν 2] := by
    apply (prefixExtensionTruth _ _ _ _).mpr
    have hh := prefixExtensionExact u (principalDecode (ν 1)) (uncode (ν 0))
    simp only [u,code_uncode,codePrincipalDecode] at hh
    rw [hh,← h.2]
    exact code_uncode _
  exact hconj hprincipal hext

def prefixHeadWitness {op : ParameterFreeReaders.Op} (slot : Nat)
    (hc : ∀ u z, op slot u z=test decomposeHeadPR u z) :
    WitnessTerm op (existsF prefixMatrix) where
  term ρ := .prim slot (.var (ρ 3)) (.var (ρ 0))
  witness ν := test decomposeHeadPR (ν 3) (ν 0)
  typed := by
    intro ρ Γ h
    exact .prim (.var (h 3 (by decide)) (natAtLevel 0)) (.var (h 0 (by decide)) (natAtLevel 0))
  eval := by
    intro ρ ν E h
    rw [← hc]
    exact .prim (.var (h 3 (by decide))) (.var (h 0 (by decide)))

def prefixTailWitness {op : ParameterFreeReaders.Op} (slot : Nat)
    (hc : ∀ u z, op slot u z=test decomposeTailPR u z) :
    WitnessTerm op prefixMatrix where
  term ρ := .prim slot (.var (ρ 4)) (.var (ρ 1))
  witness ν := test decomposeTailPR (ν 4) (ν 1)
  typed := by
    intro ρ Γ h
    exact .prim (.var (h 4 (by decide)) (natAtLevel 0)) (.var (h 1 (by decide)) (natAtLevel 0))
  eval := by
    intro ρ ν E h
    rw [← hc]
    exact .prim (.var (h 4 (by decide))) (.var (h 1 (by decide)))

/-- Actual two-existential arithmetic proof program. The literal
PR head and suffix witnesses are supplied in the plan; the QF matrix
is checked by the exact primitive relation dispatcher. -/
def prefixPlan {op : ParameterFreeReaders.Op} (hs ts : Nat)
    (hh : ∀ u z, op hs u z=test decomposeHeadPR u z)
    (ht : ∀ u z, op ts u z=test decomposeTailPR u z) :
    SkolemPlan op prefixTruth prefixExistence (fun _ => True) :=
  .all (.all (.all (.all (.exists (prefixHeadWitness hs hh)
    (.exists (prefixTailWitness ts ht) (.qf (by simp [prefixMatrix,Formula.qf,Formula.conj,Formula.neg,ltAtom,eqGraph])
      (fun ν h => prefixMatrixCorrect ν h.1.2 h.2)))))))

def splitWitnessSlotPR (f : PR 3) : PR 2 :=
  Buchholz.three f (.proj 0) (one first (.proj 1)) (one second (.proj 1))

theorem splitWitnessSlotExact (f : PR 3) (u a z : Nat) :
    test (splitWitnessSlotPR f) u (encode a z)=eval3 f u a z := by
  unfold splitWitnessSlotPR test
  simp only [runThree,runOne,runFirst,runSecond]
  change eval3 f u (Aperture.Batch.decode (encode a z)).1 (Aperture.Batch.decode (encode a z)).2=_
  rw [decoded]

def prefixSource : List (PR 2) := [decomposeHeadPR,decomposeTailPR,repeatPrefixWitnessPR,
  splitWitnessSlotPR splitCountPR,splitWitnessSlotPR splitPrefixPR,
  splitWitnessSlotPR splitHeadPR,splitWitnessSlotPR splitTailPR,one principalHeadPR (.proj 0),one second (.proj 0)]
def prefixOp : ParameterFreeReaders.Op :=
  Numeric.dispatch (Numeric.dispatcher (prefixSource++extendedRoster prefixOtherPR))
def prefixSignature : ExtendedArithmetic prefixOp :=
  concreteExtendedArithmetic prefixSource prefixOtherPR

theorem prefixHeadSlot (u z : Nat) : prefixOp 0 u z=test decomposeHeadPR u z := by
  unfold prefixOp
  rw [Numeric.dispatcherExact]
  rfl

theorem prefixTailSlot (u z : Nat) : prefixOp 1 u z=test decomposeTailPR u z := by
  unfold prefixOp
  rw [Numeric.dispatcherExact]
  rfl

def prefixExistencePlan : SkolemPlan prefixOp prefixTruth prefixExistence (fun _ => True) :=
  prefixPlan 0 1 prefixHeadSlot prefixTailSlot

theorem prefixExistenceReal (R : Candidate) (ν : Nat → Nat) :
    LevelTyped 0 [] (prefixExistencePlan.program prefixSignature.decide id)
      (prefixExistence.readerType arithmeticAtomTy) ∧
    RealComp prefixOp (prefixExistence.real prefixOp R
      (arithmeticAtomReal prefixOp R prefixTruth) ν)
      (prefixExistencePlan.program prefixSignature.decide id) [] :=
  ⟨prefixExistencePlan.closedLevelTyped prefixSignature.decide (by decide),
    prefixExistencePlan.closedReal prefixSignature.decide (by decide) R ν True.intro⟩

#print axioms prefixMatrixCorrect
#print axioms prefixExistenceReal

end ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code

theorem prefixBoundTruth (b u z : Nat) :
    prefixTruth 0 [8,b,u,z] ↔ Buchholz.eval3 Buchholz.extLEPR b u z=1 := by
  rw [prefixTagged _ _ (by simp) (by decide),prefixDispatch]
  change test (packedTernaryPredPR Buchholz.extLEPR) (pack [b,u,z]) 0=1 ↔ _
  rw [packedTernaryPredExact]

def prefixBoundMatrix : Formula :=
  .imp (.atom 0 [.lit 7,.var 3,.var 2,.var 1,.var 0])
    (.atom 0 [.lit 8,.var 2,.var 3,.var 0])

def prefixBoundStatement : Formula := .all (.all (.all (.all prefixBoundMatrix)))

theorem prefixBoundTruthStatement (ν : Nat → Nat) :
    formulaTruth prefixTruth ν prefixBoundStatement := by
  intro u b v z h
  change prefixTruth 0 [7,u,b,v,z] at h
  change prefixTruth 0 [8,b,u,z]
  exact (prefixBoundTruth _ _ _).mpr (Buchholz.extLEOfGraph _ _ _ _
    ((prefixExtensionTruth _ _ _ _).mp h))

def prefixBoundAxiom (n : Nat) : ExtendedIDAxiom prefixSignature n :=
  .universal prefixBoundStatement (by simp [prefixBoundStatement,prefixBoundMatrix,Formula.universalQF,Formula.qf])
    (by decide) (by decide) prefixBoundTruthStatement

#print axioms prefixBoundTruthStatement

end ParameterFreeReaders.ObjectID
