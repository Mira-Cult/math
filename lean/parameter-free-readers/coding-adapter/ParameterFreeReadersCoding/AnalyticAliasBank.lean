import ParameterFreeReadersCoding.AnalyticAliasProof
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (analyticGood analyticGoodLower oracleGoodScope oracleTableRel oracleTableRelLower oracleTableRelScope relationOperator accessibilityOperatorAt historyTopFromConfig)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp)

theorem acyclicLookup {D : List NamedTy} (h : Acyclic D) {n : Nat} {A : NamedTy}
    (he : D[n]?=some A) : A.general ∧ A.closedAt 0 ∧ A.namesBelow n := by
  induction h with
  | nil=>simp at he
  | @snoc D C h hg hc hh ih=>
    by_cases hn:n<D.length
    · rw [List.getElem?_append_left hn] at he; exact ih he
    · have hl: n<(D++[C]).length := List.getElem?_eq_some_iff.mp he |>.1
      simp only [List.length_append,List.length_singleton] at hl
      have e:n=D.length:=by omega
      subst n
      have hA:A=C:=by simpa using he.symm
      subst A
      exact ⟨hg,hc,hh⟩

def analyticAliasOperator (N n : Nat) (A : NamedTy) : Formula :=
  relationOperator (3+n) (oracleTableRel (analyticGood ltSymbol eqSymbol (3+N) (aliasTemplate (codedRuntimeSymbols 2) N A)))

def analyticOperators (D : List NamedTy) : List Formula :=
  simpleBank.operators ++ List.ofFn (fun n : Fin D.length=>analyticAliasOperator D.length n D[n.val])

theorem analyticOperatorsLength (D : List NamedTy) : (analyticOperators D).length=3+D.length := by
  simp [analyticOperators,simpleBank]; omega

theorem analyticOperatorsOld (D : List NamedTy) (n : Nat) (hn : n<3) :
    (analyticOperators D)[n]?=simpleBank.operators[n]? := by
  unfold analyticOperators
  rw [List.getElem?_append_left (by simpa [simpleBank] using hn)]

theorem analyticOperatorsNew (D : List NamedTy) (n : Nat) (A : NamedTy) (h : D[n]?=some A) :
    (analyticOperators D)[3+n]?=some (analyticAliasOperator D.length n A) := by
  have hn : n<D.length:=List.getElem?_eq_some_iff.mp h |>.1
  unfold analyticOperators
  rw [List.getElem?_append_right (by simp [simpleBank])]
  have he:3+n-simpleBank.operators.length=n:=by simp [simpleBank]
  rw [he,List.getElem?_ofFn]
  simp only [hn,↓reduceDIte]
  have hA:D[n]=A:=(List.getElem?_eq_some_iff.mp h).2
  rw [hA]

theorem analyticOperatorPositive (N n : Nat) (A : NamedTy) (ha : A.general)
    (hn : n<N) (hNames : A.namesBelow n) : (analyticAliasOperator N n A).pos (3+n) := by
  have hLow:=aliasTemplateLower (codedRuntimeSymbols 2) N n A ha (by change 2<3+n; omega) hn hNames
  have hR:=oracleTableRelLower (analyticGood ltSymbol eqSymbol (3+N) (aliasTemplate (codedRuntimeSymbols 2) N A)) (3+n) (analyticGoodLower (3+n) ltSymbol eqSymbol (3+N) _ hLow)
  exact ⟨Formula.lower_pos _ _ ((Formula.lower_neg _ _).mpr hR),by simp [Formula.pos]⟩

theorem analyticOperatorScoped (N n : Nat) (A : NamedTy) :
    ∀ k∈(analyticAliasOperator N n A).free,k=0 := by
  intro k hk
  have hR:=oracleTableRelScope (analyticGood ltSymbol eqSymbol (3+N) (aliasTemplate (codedRuntimeSymbols 2) N A))
    (oracleGoodScope _ _ _)
  change ∀ q∈(oracleTableRel (analyticGood ltSymbol eqSymbol (3+N) (aliasTemplate (codedRuntimeSymbols 2) N A))).free,q<2 at hR
  unfold analyticAliasOperator relationOperator at hk
  simp only [Formula.free,Formula.free_neg,NTerm.free,mem_bindFree,List.mem_append,List.mem_singleton] at hk
  rcases hk with hk|hk
  · have h:=hR _ hk; omega
  · omega

theorem analyticLookupNew (D : List NamedTy) (i : Nat) (A : Formula)
    (hi : 3≤i) (h : (analyticOperators D)[i]?=some A) :
    ∃ n C, i=3+n ∧ D[n]?=some C ∧ A=analyticAliasOperator D.length n C := by
  have hl: i<(analyticOperators D).length:=List.getElem?_eq_some_iff.mp h |>.1
  rw [analyticOperatorsLength] at hl
  let n:=i-3
  have hn:n<D.length:=by unfold n; omega
  have e:i=3+n:=by unfold n; omega
  let C:=D[n]
  have hc:D[n]?=some C:=List.getElem?_eq_some_iff.mpr ⟨hn,rfl⟩
  have hh:=analyticOperatorsNew D n C hc
  rw [e,hh] at h
  exact ⟨n,C,e,hc,(Option.some.inj h).symm⟩

def analyticBank {D : List NamedTy} (h : Acyclic D) : Bank where
  operators:=analyticOperators D
  positive:=by
    intro i A hi
    by_cases hOld:i<3
    · exact simpleBank.positive i A (by rwa [analyticOperatorsOld _ _ hOld] at hi)
    · obtain ⟨n,C,e,hc,hA⟩:=analyticLookupNew D i A (by omega) hi
      subst i; subst A
      have hC:=acyclicLookup h hc
      exact analyticOperatorPositive D.length n C hC.1 (List.getElem?_eq_some_iff.mp hc |>.1) hC.2.2

theorem analyticBankScoped {D : List NamedTy} (h : Acyclic D) : (analyticBank h).scoped := by
  intro i A hi
  change (analyticOperators D)[i]?=some A at hi
  by_cases hOld:i<3
  · exact simpleBankScoped i A (by rwa [analyticOperatorsOld _ _ hOld] at hi)
  · obtain ⟨n,C,e,hc,hA⟩:=analyticLookupNew D i A (by omega) hi
    subst A
    exact analyticOperatorScoped D.length n C

theorem analyticBankLength {D : List NamedTy} (h : Acyclic D) : (analyticBank h).operators.length=3+D.length :=
  analyticOperatorsLength D

theorem analyticBankOld {D : List NamedTy} (h : Acyclic D) (n : Nat) (hn : n<3) :
    (analyticBank h).operator n=simpleBank.operator n := by
  unfold Bank.operator analyticBank
  rw [analyticOperatorsOld _ _ hn]

theorem analyticBankNew {D : List NamedTy} (h : Acyclic D) (n : Nat) (A : NamedTy) (he : D[n]?=some A) :
    (analyticBank h).operator (3+n)=analyticAliasOperator D.length n A := by
  unfold Bank.operator analyticBank
  rw [analyticOperatorsNew _ _ _ he]; rfl

/-- Every admitted named positive reader, with arbitrary acyclic alias
declarations, has its literal configuration accessibility derivation
in a bank of exactly three plus the number of named declarations. -/
noncomputable def analyticAliasesConfig (history : PR 2) (p : PR 3)
    {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A) :
    StandardProof (analyticBank bank) (runtimeTruth history p) [.row 2 (.num (configCode (.eval t [] .done))) true] := by
  have hB : (analyticBank bank).operator 2=configOperator 2 stepSymbol:=analyticBankOld bank 2 (by decide)
  have hi : 2<(analyticBank bank).operators.length:=by rw [analyticBankLength];omega
  apply namedConfig history p 2 hB hi bank (analyticNames D.length) (analyticNamesClosed D.length) _ h (fun _=>truePred)
  intro n C he
  have hc:=acyclicLookup bank he
  have hn:=List.getElem?_eq_some_iff.mp he |>.1
  exact analyticAliasProof history p D.length n C hc.1 hc.2.1 hn hc.2.2 (analyticBankNew bank n C he)
    (by rw [analyticBankLength];omega) (analyticBankOld bank 1 (by decide)) (by rw [analyticBankLength];omega)

noncomputable def analyticAliasesHistory (p : PR 3) {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (h : PositiveTyped D [] t A) :
    StandardProof (analyticBank bank) (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  historyTopFromConfig (runtimeParity _ _) p t (truthHistory _ _) 2 1 ltSymbol eqSymbol stepSymbol
    (truthLt _ _) (truthEq _ _) (truthStep _ _) (analyticBankOld bank 0 (by decide))
    (by rw [analyticBankLength];omega) (analyticBankOld bank 1 (by decide))
    (by rw [analyticBankLength];omega) (analyticBankOld bank 2 (by decide))
    (by rw [analyticBankLength];omega) (analyticAliasesConfig _ p bank h)

noncomputable def analyticAliasesLabel (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy} (bank : Acyclic D) (h : PositiveTyped D [] t A)
    (xs : List Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  readerConventionalLabel p t (analyticBank bank) (analyticBankScoped bank) _ 0 (truthHistory _ _)
    (analyticBankOld bank 0 (by decide)) (analyticAliasesHistory p bank h) xs hx

theorem analyticAliasesLabelStrict (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy} (bank : Acyclic D) (h : PositiveTyped D [] t A)
    (xs : List Nat) (n : Nat) (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (analyticAliasesLabel p bank h (xs++[n]) hy) (analyticAliasesLabel p bank h xs hx) :=
  readerConventionalLabelStrict p t (analyticBank bank) (analyticBankScoped bank) _ 0 (truthHistory _ _)
    (analyticBankOld bank 0 (by decide)) (analyticAliasesHistory p bank h) xs n hx hy

#print axioms analyticAliasesConfig
#print axioms analyticAliasesHistory
#print axioms analyticAliasesLabelStrict
end ParameterFreeReaders.Buchholz.ID.Candidates
