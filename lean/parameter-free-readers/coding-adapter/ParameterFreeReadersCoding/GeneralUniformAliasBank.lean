import ParameterFreeReadersCoding.GeneralWitnessComplete
import ParameterFreeReadersCoding.UniformAliasBank
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp contradiction weaken)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (historyTopFromConfig)
variable {B : Bank}

theorem generalClosedPred (s : RuntimeSymbols) (names : Nat→Formula) (hn : ClosedNames names)
    (ρ : Nat→Formula) (A : NamedTy) (hc : A.closedAt 0) :
    ∀ n∈(generalPred s names ρ A).free,n=0 := by
  apply unaryOfParamFixed
  intro σ
  rw [generalPredParam,namesParamEq names hn]
  exact generalPredAgree s names _ _ A 0 hc (fun _ h=>False.elim (Nat.not_lt_zero _ h))

theorem generalPredNamesEq (s : RuntimeSymbols) (names N ρ : Nat→Formula)
    (A : NamedTy) (k : Nat) (hk : A.namesBelow k)
    (he : ∀ i<k,names i=N i) :
    generalPred s names ρ A=generalPred s N ρ A := by
  induction A generalizing ρ with
  | nat | var=>rfl
  | named n=>exact he n hk
  | arr A C ihA ihC=>simp only [generalPred,ihA _ hk.1,ihC _ hk.2]
  | all C ih=>simp only [generalPred,ih _ hk]

/-- Complete and sound literal witness dictionary for a general
closed declaration whose quantified variables have one variance each,
including arbitrarily nested universals and right-spine arrows. -/
noncomputable def generalUniformAliasProof (history : PR 2) (p : PR 3) (s : RuntimeSymbols)
    (names : Nat→Formula) (hn : ClosedNames names) (i : Nat)
    (A : NamedTy) (ha : A.general) (hc : A.closedAt 0) (hb : uniformlyBound A)
    (he : names i=generalPred s names (fun _=>truePred) A) :
    AliasWitnessProof B (runtimeTruth history p) s names i A where
  witness:=canonicalWitness A
  complete:=fun ρ=>by
    have en : shiftPred ∘ names=names := namesParamEq names hn _
    have ei : shiftPred (names i)=names i := congrFun en i
    rw [en,ei,he,generalPredAgree s names _ (shiftPred ∘ ρ) A 0 hc (fun _ h=>False.elim (Nat.not_lt_zero _ h))]
    exact generalWitnessComplete history p s A ha names (shiftPred ∘ ρ) (.var 0)
  sound:=fun ρ v W Q=>by
    have en : shiftPred ∘ names=names := namesParamEq names hn _
    have ei : shiftPred (names i)=names i := congrFun en i
    rw [en,ei,he,generalPredAgree s names _ ρ A 0 hc (fun _ h=>False.elim (Nat.not_lt_zero _ h))]
    let P:=read (generalPred s names ρ A) v
    let G:=structuredBad s A names ρ v W
    have d : Derives B (runtimeTruth history p) [G] P.neg :=
      generalWitnessSound history p s A ha hb names ρ v W
    exact contradiction (hyp List.mem_cons_self) (weaken (by
      intro q hq; have e:=List.mem_singleton.mp hq; subst q
      exact List.mem_cons_of_mem _ List.mem_cons_self) d)

def GeneralUniformSpec (s : RuntimeSymbols) (D : List NamedTy) (names : Nat→Formula) : Prop :=
  ∀ (i : Nat) A, D[i]?=some A →
    A.general ∧ A.closedAt 0 ∧ names i=generalPred s names (fun _=>truePred) A

theorem generalUniformExists (s : RuntimeSymbols) {D : List NamedTy} (h : Acyclic D) :
    ∃ names,ClosedNames names ∧ GeneralUniformSpec s D names := by
  induction h with
  | nil=>
    refine ⟨fun _=>truePred,?_,?_⟩
    · intro i n hn; cases hn
    · intro i A he; simp at he
  | @snoc D A h hg hc hk ih=>
    obtain ⟨names,hn,hσ⟩:=ih
    let F:=generalPred s names (fun _=>truePred) A
    have hf : ∀ n∈F.free,n=0 := generalClosedPred _ _ hn _ A hc
    let N := fun i=>if i=D.length then F else names i
    have hN : ∀ i<D.length,N i=names i := by intro i hi; simp [N,Nat.ne_of_lt hi]
    refine ⟨N,?_,?_⟩
    · intro i n hmem
      by_cases e : i=D.length
      · exact hf n (by simpa [N,e] using hmem)
      · exact hn i n (by simpa [N,e] using hmem)
    · intro i C he
      by_cases hi : i<D.length
      · rw [List.getElem?_append_left hi] at he
        obtain ⟨L,hL⟩:=h.resolve
        have hbelow:=hL.names he
        have hC:=hσ i C he
        refine ⟨hC.1,hC.2.1,?_⟩
        rw [hN i hi,hC.2.2]
        exact generalPredNamesEq s names N _ C i hbelow (fun j hj=>(hN j (Nat.lt_trans hj hi)).symm)
      · have hi' : i=D.length := by
          have hm : i<(D++[A]).length := List.getElem?_eq_some_iff.mp he |>.1
          simp only [List.length_append,List.length_singleton] at hm
          omega
        subst i
        have eCA : C=A := by simpa using he.symm
        subst C
        refine ⟨hg,hc,?_⟩
        rw [show N D.length=F by simp [N]]
        exact generalPredNamesEq s names N _ A _ hk (fun i hi=>(hN i hi).symm)

noncomputable def generalUniformAliasesConfig (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ C∈D,uniformlyBound C)
    (h : PositiveTyped D [] t A) :
    StandardProof B (runtimeTruth history p) [.row i (.num (configCode (.eval t [] .done))) true] := by
  let s:=codedRuntimeSymbols i
  let e:=generalUniformExists s bank
  let names:=Classical.choose e
  have hn:ClosedNames names:=(Classical.choose_spec e).1
  have hσ:GeneralUniformSpec s D names:=(Classical.choose_spec e).2
  apply namedConfig history p i hB hi bank names hn _ h (fun _=>truePred)
  intro n C he
  have hh:=hσ n C he
  exact generalUniformAliasProof history p s names hn n C hh.1 hh.2.1 (hD C (List.mem_of_getElem? he)) hh.2.2

noncomputable def generalUniformAliasesHistory (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ C∈D,uniformlyBound C)
    (h : PositiveTyped D [] t A) :
    StandardProof simpleBank (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  historyTopFromConfig (runtimeParity _ _) p t (truthHistory _ _) 2 1 ltSymbol eqSymbol stepSymbol
    (truthLt _ _) (truthEq _ _) (truthStep _ _) rfl (by decide) rfl (by decide) rfl (by decide)
    (generalUniformAliasesConfig _ p 2 rfl (by decide) bank hD h)

noncomputable def generalUniformAliasesLabel (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ C∈D,uniformlyBound C)
    (h : PositiveTyped D [] t A) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  readerConventionalLabel p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (generalUniformAliasesHistory p bank hD h) xs hx

theorem generalUniformAliasesLabelStrict (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ C∈D,uniformlyBound C)
    (h : PositiveTyped D [] t A) (xs : List Nat) (n : Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (generalUniformAliasesLabel p bank hD h (xs++[n]) hy) (generalUniformAliasesLabel p bank hD h xs hx) :=
  readerConventionalLabelStrict p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (generalUniformAliasesHistory p bank hD h) xs n hx hy

#print axioms generalUniformAliasProof
#print axioms generalUniformAliasesConfig
#print axioms generalUniformAliasesHistory
#print axioms generalUniformAliasesLabelStrict
end ParameterFreeReaders.Buchholz.ID.Candidates
