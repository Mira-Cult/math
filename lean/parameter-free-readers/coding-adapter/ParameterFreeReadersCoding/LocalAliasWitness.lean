import ParameterFreeReadersCoding.AdmissibleConfig
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp contradiction)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- A local closed type has no dependence on assignment of free type
variables. This is syntactic equality of its literal arithmetic formula. -/
theorem localPredClosed (s : RuntimeSymbols) (names ρ τ : Nat→Formula) (A : NamedTy)
    (ha : A.localType) (hc : A.closedAt 0) :
    localPred s names ρ A=localPred s names τ A := by
  induction A with
  | nat | named=>rfl
  | var n=>exact False.elim (Nat.not_lt_zero n hc)
  | arr a b ia ib=>
    unfold localPred
    rw [ia ha.1 hc.1,ib ha.2 hc.2]
  | all=>exact False.elim ha

/-- Local alias membership can be an actual arithmetic formula,
rather than introducing a new positive inductive-definition row. -/
def localAliasProof (s : RuntimeSymbols) (names : Nat→Formula) (hn : ClosedNames names)
    (i : Nat) (A : NamedTy) (ha : A.localType) (hc : A.closedAt 0)
    (τ : Nat→Formula) (he : names i=localPred s names τ A) :
    AliasWitnessProof B truth s names i A where
  witness := .dummy
  complete := fun ρ=>by
    have eN : shiftPred ∘ names=names := namesParamEq names hn _
    have e : shiftPred (names i)=names i := congrFun eN i
    rw [structuredBadLocal _ _ ha,eN,e,he,localPredClosed s names (shiftPred ∘ ρ) τ A ha hc]
    exact hyp List.mem_cons_self
  sound := fun ρ v W Q=>by
    have eN : shiftPred ∘ names=names := namesParamEq names hn _
    have e : shiftPred (names i)=names i := congrFun eN i
    rw [structuredBadLocal _ _ ha,eN,e,he,localPredClosed s names ρ τ A ha hc]
    exact contradiction (hyp List.mem_cons_self) (hyp (List.mem_cons_of_mem _ List.mem_cons_self))

#print axioms localAliasProof
end ParameterFreeReaders.Buchholz.ID.Candidates

namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders
theorem unaryOfParamFixed (F : Formula) (h : ∀ σ, paramSubst F σ=F) :
    ∀ n∈F.free,n=0 := by
  intro n hn
  rw [←h (fun _=>.num 0)] at hn
  obtain ⟨j,_,hj⟩:=Formula.free_subst _ _ hn
  cases j with
  | zero=>simpa [subLift,NTerm.free] using hj
  | succ j=>simp [subLift,NTerm.free,NTerm.rename] at hj

theorem closedLocalPred (s : RuntimeSymbols) (names : Nat→Formula) (hn : ClosedNames names)
    (ρ : Nat→Formula) (A : NamedTy) (ha : A.localType) (hc : A.closedAt 0) :
    ∀ n∈(localPred s names ρ A).free,n=0 := by
  apply unaryOfParamFixed
  intro σ
  rw [localPred_param _ _ _ _ ha,namesParamEq names hn]
  exact localPredClosed s names _ _ A ha hc

theorem localPredNamesEq (s : RuntimeSymbols) (names N ρ : Nat→Formula)
    (A : NamedTy) (ha : A.localType) (k : Nat) (hk : A.namesBelow k)
    (he : ∀ i<k,names i=N i) :
    localPred s names ρ A=localPred s N ρ A := by
  induction A with
  | nat | var=>rfl
  | named n=>exact he n hk
  | arr a b ia ib=>
    unfold localPred
    rw [ia ha.1 hk.1,ib ha.2 hk.2]
  | all=>exact False.elim ha

def SimpleAliasSpec (s : RuntimeSymbols) (D : List NamedTy) (names : Nat→Formula) : Prop :=
  ∀ (i : Nat) A, D[i]?=some A →
    (A.localType ∧ A.closedAt 0 ∧ names i=localPred s names (fun _=>truePred) A) ∨
    (A=extremePoly ∧ names i=extremePred s)

theorem simpleAliasExists (s : RuntimeSymbols) {D : List NamedTy} (h : Acyclic D)
    (hD : ∀ A∈D,A.localType ∨ A=extremePoly) :
    ∃ names,ClosedNames names ∧ SimpleAliasSpec s D names := by
  induction h with
  | nil=>
    refine ⟨fun _=>truePred,?_,?_⟩
    · intro i n hn; cases hn
    · intro i A he; simp at he
  | @snoc D A h hg hc hk ih=>
    obtain ⟨names,hn,hσ⟩:=ih (fun a ha=>hD a (List.mem_append_left _ ha))
    classical
    let F := if A.localType then localPred s names (fun _=>truePred) A else extremePred s
    have hf : ∀ n∈F.free,n=0 := by
      unfold F
      split
      · exact closedLocalPred s names hn _ A ‹A.localType› hc
      · exact extremeClosed s 0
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
        obtain ⟨E,hE⟩:=h.resolve
        have hb:=hE.names he
        rcases hσ i C he with hC|hC
        · left
          refine ⟨hC.1,hC.2.1,?_⟩
          rw [hN i hi,hC.2.2]
          exact localPredNamesEq s names N _ C hC.1 i hb (fun j hj=>(hN j (Nat.lt_trans hj hi)).symm)
        · right; exact ⟨hC.1,(hN i hi).trans hC.2⟩
      · have hi' : i=D.length := by
          have hm : i<(D++[A]).length := List.getElem?_eq_some_iff.mp he |>.1
          simp only [List.length_append,List.length_singleton] at hm
          omega
        subst i
        have eCA : C=A := by simpa using he.symm
        subst C
        rw [show N D.length=F by simp [N]]
        by_cases ha : A.localType
        · left
          refine ⟨ha,hc,?_⟩
          simp only [F,ite_eq_left ha]
          exact localPredNamesEq s names N _ A ha _ hk (fun i hi=>(hN i hi).symm)
        · right
          refine ⟨(hD A (by simp)).resolve_left ha,?_⟩
          simp [F,ha]

#print axioms simpleAliasExists
end ParameterFreeReaders.Buchholz.ID.Candidates

namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.KB ParameterFreeReaders Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (historyTopFromConfig)
variable {B : Bank}

/-- All acyclic banks of local closed aliases and ∀X.X aliases admit
actual ordinary finite ID source extraction. Local declarations may
refer to earlier universally quantified names. -/
noncomputable def simpleAliasesConfig (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ C∈D,C.localType ∨ C=extremePoly)
    (h : PositiveTyped D [] t A) :
    StandardProof B (runtimeTruth history p) [.row i (.num (configCode (.eval t [] .done))) true] := by
  classical
  let s:=codedRuntimeSymbols i
  let e:=simpleAliasExists s bank hD
  let names:=Classical.choose e
  have hn:ClosedNames names:=(Classical.choose_spec e).1
  have hσ:SimpleAliasSpec s D names:=(Classical.choose_spec e).2
  apply namedConfig history p i hB hi bank names hn _ h (fun _=>truePred)
  intro n C he
  by_cases hl : C.localType
  · have hh := (hσ n C he).resolve_right (fun he=>by rw [he.1] at hl; exact hl)
    exact localAliasProof s names hn n C hl hh.2.1 _ hh.2.2
  · have hh := (hσ n C he).resolve_left (fun h=>hl h.1)
    rw [hh.1]
    exact extremeAliasProof history p s names n hh.2

noncomputable def simpleAliasesHistory (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ C∈D,C.localType ∨ C=extremePoly)
    (h : PositiveTyped D [] t A) :
    StandardProof simpleBank (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  historyTopFromConfig (runtimeParity _ _) p t (truthHistory _ _) 2 1 ltSymbol eqSymbol stepSymbol
    (truthLt _ _) (truthEq _ _) (truthStep _ _) rfl (by decide) rfl (by decide) rfl (by decide)
    (simpleAliasesConfig _ p 2 rfl (by decide) bank hD h)

noncomputable def simpleAliasesLabel (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ C∈D,C.localType ∨ C=extremePoly)
    (h : PositiveTyped D [] t A) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  readerConventionalLabel p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (simpleAliasesHistory p bank hD h) xs hx

theorem simpleAliasesLabelStrict (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ C∈D,C.localType ∨ C=extremePoly)
    (h : PositiveTyped D [] t A) (xs : List Nat) (n : Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (simpleAliasesLabel p bank hD h (xs++[n]) hy) (simpleAliasesLabel p bank hD h xs hx) :=
  readerConventionalLabelStrict p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (simpleAliasesHistory p bank hD h) xs n hx hy

#print axioms simpleAliasesConfig
#print axioms simpleAliasesHistory
#print axioms simpleAliasesLabelStrict
end ParameterFreeReaders.Buchholz.ID.Candidates
