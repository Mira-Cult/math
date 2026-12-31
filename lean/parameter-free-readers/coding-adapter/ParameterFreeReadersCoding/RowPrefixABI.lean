import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.PrincipalPairArithmetic

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code Buchholz RowRealizability

/-- The shared append-only arithmetic signature includes the principal
pair checker, so word induction and row recursion use one ABI. -/
def rowPrefixRoster : List (PR 2) := prefixRoster
def rowPrefixOtherPR : PR 2 := Buchholz.three
  (Numeric.dispatcher rowPrefixRoster) (.proj 0) (.proj 1) .zero
def rowPrefixTruth := extTruth rowPrefixOtherPR
def rowPrefixOp : ParameterFreeReaders.Op :=
  Numeric.dispatch (Numeric.dispatcher (prefixSource++extendedRoster rowPrefixOtherPR))
def rowPrefixSignature : ExtendedArithmetic rowPrefixOp :=
  concreteExtendedArithmetic prefixSource rowPrefixOtherPR

theorem rowPrefixDispatch (tag w : Nat) :
    test rowPrefixOtherPR tag w=((rowPrefixRoster[tag]?).map (fun p => test p w 0)).getD 0 := by
  unfold rowPrefixOtherPR test
  rw [Buchholz.runThree]
  change Numeric.dispatch (Numeric.dispatcher rowPrefixRoster) tag w 0=_
  exact Numeric.dispatcherExact _ _ _ _

theorem rowPrefixTagged (tag : Nat) (args : List Nat) (hlen : 2≤args.length) (h : tag≠0) :
    rowPrefixTruth 0 (tag::args) ↔ test rowPrefixOtherPR tag (pack args)=1 := by
  unfold rowPrefixTruth extTruth
  simp only [List.length_cons,List.headD_cons,List.tail_cons]
  have hs : True ∧ 3≤args.length+1 := ⟨True.intro,by omega⟩
  rw [ite_eq_left hs]
  unfold extendedCheckPR test
  simp only [runChoose,runEq,runTwo,runInc]
  change (if tag=0 then _ else if test rowPrefixOtherPR tag (pack args)=1 then 1 else 0)=1 ↔ _
  rw [ite_eq_right h]
  simp
  rfl

theorem rowPrincipalPairTruth (i t p : Nat) :
    rowPrefixTruth 0 [12,i,t,p] ↔ test principalPairGraphPR (pack [i,t,p]) 0=1 := by
  rw [rowPrefixTagged _ _ (by simp) (by decide),rowPrefixDispatch]
  rfl

theorem rowPrincipalCompareTruth (p q : Nat) :
    rowPrefixTruth 0 [2,p,q] ↔ test principalComparePR p q=1 := by
  rw [rowPrefixTagged _ _ (by simp) (by decide),rowPrefixDispatch]
  change test (packedBinaryPredPR principalComparePR) (pack [p,q]) 0=1 ↔ _
  rw [packedBinaryPredExact]

theorem pairOrderTruth (i : Nat) (ν : Nat → Nat) :
    formulaTruth rowPrefixTruth ν (pairOrderStatement i) := by
  intro t u p q hp hq hlt
  change rowPrefixTruth 0 [12,i,t,p] at hp
  change rowPrefixTruth 0 [12,i,u,q] at hq
  change rowPrefixTruth 0 [2,q,p] at hlt
  change test comparePR u t=1
  exact principalPairOrderExact i t u p q ((rowPrincipalPairTruth _ _ _).mp hp)
    ((rowPrincipalPairTruth _ _ _).mp hq) ((rowPrincipalCompareTruth _ _).mp hlt)

def pairOrderAxiom (m i : Nat) : ExtendedIDAxiom rowPrefixSignature m :=
  .universal (pairOrderStatement i)
    (by simp [pairOrderStatement,allClose,pairOrderBody,Formula.universalQF,Formula.qf,
      principalPairAtom,ltAtom])
    (by simp [pairOrderStatement,allClose,pairOrderBody,Formula.vars,Argument.vars,principalPairAtom,ltAtom])
    (by simp [pairOrderStatement,allClose,pairOrderBody,AvoidFrom,rowSymbol,principalPairAtom,ltAtom]) (pairOrderTruth i)

def sliceTIProgram (m i : Nat) (D Q : Formula) : ParameterFreeReaders.Term :=
  (sliceTIScoped i D Q).proof.linked [(pairOrderAxiom m i).program,
    closedDNEProgram 4 (principalPairAtom i (.var 0) (.var 1)),
    closedDNEProgram 4 (unaryAt D 4 0),closedDNEProgram 3 (unaryAt Q 3 0),
    closedDNEProgram 2 (principalPairAtom i (.var 0) (.var 1)),
    closedDNEProgram 2 (unaryAt D 2 0),closedDNEProgram 1 Q]

theorem sliceTIProgramLevel (m i : Nat) (D Q : Formula) :
    LevelTyped m [] (sliceTIProgram m i D Q)
      ((sliceTIStatement i D Q).readerType (rowAtomType arithmeticBaseTy m)) := by
  apply (sliceTIScoped i D Q).proof.linkedLevelTyped
    (Nat.eq_zero_of_le_zero (sliceTIScoped i D Q).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  refine ⟨(pairOrderAxiom m i).programLevelTyped,?_,?_,?_,?_,?_,?_,True.intro⟩
  all_goals apply closedDNELevel
  all_goals intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
    ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
    rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩

theorem sliceTIProgramReal (m i : Nat) (D Q : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((sliceTIStatement i D Q).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (sliceTIProgram m i D Q) [] := by
  apply (sliceTIScoped i D Q).proof.linkedReal
    (Nat.eq_zero_of_le_zero (sliceTIScoped i D Q).need)
  exact ⟨Mdl.axiomReal (pairOrderAxiom m i) (by prefix_bounded) R ν,
    closedDNEReal Mdl.op R _ 4 _ ν,closedDNEReal Mdl.op R _ 4 _ ν,
    closedDNEReal Mdl.op R _ 3 _ ν,closedDNEReal Mdl.op R _ 2 _ ν,
    closedDNEReal Mdl.op R _ 2 _ ν,closedDNEReal Mdl.op R _ 1 _ ν,True.intro⟩

#print axioms rowPrincipalPairTruth
#print axioms pairOrderTruth
#print axioms sliceTIProgramLevel
#print axioms sliceTIProgramReal

end ParameterFreeReaders.ObjectID
