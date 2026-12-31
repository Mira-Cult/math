import ParameterFreeReadersCoding.UniformPolymorphicAlias
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB Numeric
open _root_.ParameterFreeReaders.Buchholz.ID.ND (historyTopFromConfig)
variable {B : Bank}

def UniformAlias (A : NamedTy) : Prop :=
  A.localType ∨ ∃ C b,A=.all C ∧ C.localType ∧ localPolarity 0 b C

def UniformAliasSpec (s : RuntimeSymbols) (D : List NamedTy) (names : Nat→Formula) : Prop :=
  ∀ (i : Nat) A, D[i]?=some A →
    (A.localType ∧ A.closedAt 0 ∧ names i=localPred s names (fun _=>truePred) A) ∨
    ∃ C b,A=.all C ∧ C.localType ∧ C.closedAt 1 ∧ localPolarity 0 b C ∧
      names i=polyLocalPred s (localExtremum s names C b)

def uniformFormula (s : RuntimeSymbols) (names : Nat→Formula) (A : NamedTy)
    (b : Bool) : Formula :=
  match A with
  | .all C=>polyLocalPred s (localExtremum s names C b)
  | A=>localPred s names (fun _=>truePred) A

theorem uniformAliasExists (s : RuntimeSymbols) {D : List NamedTy} (h : Acyclic D)
    (hD : ∀ A∈D,UniformAlias A) :
    ∃ names,ClosedNames names ∧ UniformAliasSpec s D names := by
  induction h with
  | nil=>
    refine ⟨fun _=>truePred,?_,?_⟩
    · intro i n hn; cases hn
    · intro i A he; simp at he
  | @snoc D A h hg hc hk ih=>
    obtain ⟨names,hn,hσ⟩:=ih (fun a ha=>hD a (List.mem_append_left _ ha))
    have hA:=hD A (by simp)
    classical
    have he : ∃ b, A.localType ∨ ∃ C,A=.all C ∧ C.localType ∧ localPolarity 0 b C := by
      rcases hA with h|⟨C,b,he,hc,hb⟩
      · exact ⟨true,Or.inl h⟩
      · exact ⟨b,Or.inr ⟨C,he,hc,hb⟩⟩
    let b:=Classical.choose he
    have hb:=Classical.choose_spec he
    let F:=uniformFormula s names A b
    have hf : ∀ n∈F.free,n=0 := by
      rcases hb with hl|⟨C,he,hC,hpol⟩
      · have e : F=localPred s names (fun _=>truePred) A := by
          cases A <;> try rfl
          exact False.elim hl
        rw [e]; exact closedLocalPred s names hn _ A hl hc
      · subst A
        exact polyLocalUnary _ _ (localExtremumUnary s names hn C hC b)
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
        rcases hσ i C he with hC|⟨Z,d,he,hZ,hZcl,hpol,hf⟩
        · left
          refine ⟨hC.1,hC.2.1,?_⟩
          rw [hN i hi,hC.2.2]
          exact localPredNamesEq s names N _ C hC.1 i hbelow (fun j hj=>(hN j (Nat.lt_trans hj hi)).symm)
        · right
          refine ⟨Z,d,he,hZ,hZcl,hpol,?_⟩
          rw [hN i hi,hf]
          subst C
          unfold localExtremum
          rw [localPredNamesEq s names N _ Z hZ i hbelow (fun j hj=>(hN j (Nat.lt_trans hj hi)).symm)]
      · have hi' : i=D.length := by
          have hm : i<(D++[A]).length := List.getElem?_eq_some_iff.mp he |>.1
          simp only [List.length_append,List.length_singleton] at hm
          omega
        subst i
        have eCA : C=A := by simpa using he.symm
        subst C
        rcases hb with hA|⟨Z,e,hZ,hpol⟩
        · left
          refine ⟨hA,hc,?_⟩
          rw [show N D.length=F by simp [N]]
          have e : F=localPred s names (fun _=>truePred) A := by
            cases A <;> try rfl
            exact False.elim hA
          rw [e]
          exact localPredNamesEq s names N _ A hA _ hk (fun i hi=>(hN i hi).symm)
        · right
          subst A
          refine ⟨Z,b,rfl,hZ,hc,hpol,?_⟩
          rw [show N D.length=F by simp [N]]
          change polyLocalPred s (localExtremum s names Z b)=polyLocalPred s (localExtremum s N Z b)
          unfold localExtremum
          rw [localPredNamesEq s names N _ Z hZ _ hk (fun i hi=>(hN i hi).symm)]

noncomputable def uniformAliasesConfig (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {D : List NamedTy} {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ C∈D,UniformAlias C)
    (h : PositiveTyped D [] t A) :
    StandardProof B (runtimeTruth history p) [.row i (.num (configCode (.eval t [] .done))) true] := by
  classical
  let s:=codedRuntimeSymbols i
  let e:=uniformAliasExists s bank hD
  let names:=Classical.choose e
  have hn:ClosedNames names:=(Classical.choose_spec e).1
  have hσ:UniformAliasSpec s D names:=(Classical.choose_spec e).2
  apply namedConfig history p i hB hi bank names hn _ h (fun _=>truePred)
  intro n C he
  by_cases hl : C.localType
  · have hh := (hσ n C he).resolve_right (fun h=>by
      obtain ⟨Z,b,hZ,_⟩:=h
      rw [hZ] at hl; exact hl)
    exact localAliasProof s names hn n C hl hh.2.1 _ hh.2.2
  · let hh := (hσ n C he).resolve_left (fun h=>hl h.1)
    let Z:=Classical.choose hh
    let b:=Classical.choose (Classical.choose_spec hh)
    have hz:=Classical.choose_spec (Classical.choose_spec hh)
    rw [hz.1]
    exact uniformPolyAliasProof history p s names hn n Z hz.2.1 hz.2.2.1 b hz.2.2.2.1 hz.2.2.2.2

noncomputable def uniformAliasesHistory (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ C∈D,UniformAlias C)
    (h : PositiveTyped D [] t A) :
    StandardProof simpleBank (runtimeTruth (augmentedHistoryPR p t) p) [.row 0 (.num 0) true] :=
  historyTopFromConfig (runtimeParity _ _) p t (truthHistory _ _) 2 1 ltSymbol eqSymbol stepSymbol
    (truthLt _ _) (truthEq _ _) (truthStep _ _) rfl (by decide) rfl (by decide) rfl (by decide)
    (uniformAliasesConfig _ p 2 rfl (by decide) bank hD h)

noncomputable def uniformAliasesLabel (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ C∈D,UniformAlias C)
    (h : PositiveTyped D [] t A) (xs : List Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs) : Buchholz.Term :=
  readerConventionalLabel p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (uniformAliasesHistory p bank hD h) xs hx

theorem uniformAliasesLabelStrict (p : PR 3) {D : List NamedTy}
    {t : ParameterFreeReaders.Term} {A : NamedTy}
    (bank : Acyclic D) (hD : ∀ C∈D,UniformAlias C)
    (h : PositiveTyped D [] t A) (xs : List Nat) (n : Nat)
    (hx : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) xs)
    (hy : History.Legal (LabelStep (dispatch p)) (.eval t [] .done) (xs++[n])) :
    Buchholz.LT (uniformAliasesLabel p bank hD h (xs++[n]) hy) (uniformAliasesLabel p bank hD h xs hx) :=
  readerConventionalLabelStrict p t simpleBank simpleBankScoped _ 0 (truthHistory _ _) rfl (uniformAliasesHistory p bank hD h) xs n hx hy

#print axioms uniformAliasesConfig
#print axioms uniformAliasesHistory
#print axioms uniformAliasesLabelStrict
#print axioms uniformAliasExists
end ParameterFreeReaders.Buchholz.ID.Candidates
