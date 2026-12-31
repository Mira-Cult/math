import ParameterFreeReadersCoding.LocalCandidateVariance
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight orElim orLeft contradiction weaken)
variable {B : Bank}

def extremum (b : Bool) : Formula := if b then falsePred else truePred

theorem extremumFixed (b : Bool) (σ : Nat→NTerm) :
    paramSubst (extremum b) σ=extremum b := by cases b <;> rfl

theorem extremumUnary (b : Bool) : ∀ n∈(extremum b).free,n=0 :=
  unaryOfParamFixed _ (extremumFixed b)

theorem localPredAgree (s : RuntimeSymbols) (names ρ τ : Nat→Formula) (A : NamedTy)
    (ha : A.localType) (k : Nat) (hc : A.closedAt k) (he : ∀ i<k,ρ i=τ i) :
    localPred s names ρ A=localPred s names τ A := by
  induction A with
  | nat | named=>rfl
  | var i=>exact he i hc
  | arr A C ihA ihC=>
    unfold localPred
    rw [ihA ha.1 hc.1,ihC ha.2 hc.2]
  | all C=>exact False.elim ha

theorem unaryPredFixed (C : Formula) (h : ∀ n∈C.free,n=0) (σ : Nat→NTerm) :
    paramSubst C σ=C :=
  congrFun (namesParamEq (fun _=>C) (fun _=>h) σ) 0

theorem goodUnary (s : RuntimeSymbols) (C : Formula) (h : ∀ n∈C.free,n=0) :
    ∀ n∈(good s C).free,n=0 := by
  apply unaryOfParamFixed
  intro σ
  rw [good_param,unaryPredFixed _ h]

theorem unaryReadZero (C : Formula) (h : ∀ n∈C.free,n=0) :
    read C (.var 0)=C := by
  unfold read inst
  calc
    _=C.subst NTerm.var := by
      apply Formula.subst_congr
      intro n hn; have e:=h n hn; subst n; rfl
    _=_:=Formula.subst_var C

theorem structuredGoodRead (s : RuntimeSymbols) (C : NamedTy) (hc : C.localType)
    (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    structuredGood s C names ρ k W=read (good s (localPred s names ρ C)) k := by
  rw [structuredGoodLocal _ _ hc,witnessedGoodLocal _ _ hc]

def localExtremum (s : RuntimeSymbols) (names : Nat→Formula) (C : NamedTy) (b : Bool) : Formula :=
    localPred s names (fun _=>extremum b) C

theorem localExtremumUnary (s : RuntimeSymbols) (names : Nat→Formula) (hn : ClosedNames names)
    (C : NamedTy) (hc : C.localType) (b : Bool) :
    ∀ n∈(localExtremum s names C b).free,n=0 := by
  apply unaryOfParamFixed
  intro σ
  unfold localExtremum
  rw [localPred_param _ _ _ _ hc,namesParamEq names hn]
  have e : (fun _ : Nat=>paramSubst (extremum b) σ)=fun _=>extremum b := by funext i; exact extremumFixed _ _
  rw [e]

/-- The extremal instantiation is a genuine minimal candidate for
every local one-variance body; arbitrary numerical parameters in the
other assignment templates are preserved. -/
noncomputable def extremalLower (history : PR 2) (p : PR 3) (s : RuntimeSymbols)
    (names ρ : Nat→Formula) (C : NamedTy) (hc : C.localType) (hcl : C.closedAt 1)
    (b : Bool) (hb : localPolarity 0 b C) (U : Formula) :
    InstImp B (runtimeTruth history p) (localExtremum s names C b)
      (localPred s names (extendAssignment U ρ) C) := by
  let E:=extremum b
  have e : localExtremum s names C b=localPred s names (extendAssignment E ρ) C := by
    apply localPredAgree _ _ _ _ _ hc 1 hcl
    intro j hj
    have hz : j=0 := by omega
    subst j
    rfl
  rw [e]
  cases b with
  | true=>
    apply localVariance s names (extendAssignment E ρ) (extendAssignment U ρ) 0 _ _ C true hb
    · intro j hj; cases j with | zero=> contradiction | succ j=>rfl
    · intro v η
      change Derives B (runtimeTruth history p) [falsePred] (inst U v η)
      have ht : Derives B (runtimeTruth history p) [falsePred] truePred :=
        theoremIn (.arithmetic eqSymbol [.num 0,.num 0] true (fun env=>(truthEq _ _ _ _).mpr rfl))
      exact contradiction ht (hyp List.mem_cons_self)
  | false=>
    apply localVariance s names (extendAssignment U ρ) (extendAssignment E ρ) 0 _ _ C false hb
    · intro j hj; cases j with | zero=> contradiction | succ j=>rfl
    · intro v η
      change Derives B (runtimeTruth history p) [inst U v η] truePred
      exact theoremIn (.arithmetic eqSymbol [.num 0,.num 0] true (fun env=>(truthEq _ _ _ _).mpr rfl))

/-- Literal polymorphic value predicate for a local extremal
instantiation of the body. -/
def polyLocalPred (s : RuntimeSymbols) (P : Formula) : Formula :=
  .conj (.arith s.poly [.var 0] true) (.all (.disj (good s P).neg (openOK s (.var 1) (.var 0))))

theorem unarySubstSame (C : Formula) (hc : ∀ n∈C.free,n=0) (σ : Nat→NTerm) (h : σ 0=.var 0) :
    C.subst σ=C := by
  calc
    _=C.subst NTerm.var := by
      apply Formula.subst_congr
      intro n hn; have he:=hc n hn; subst n; exact h
    _=_:=Formula.subst_var C

theorem polyLocalRead (s : RuntimeSymbols) (P : Formula) (hP : ∀ n∈P.free,n=0) (v : NTerm) :
    read (polyLocalPred s P) v=.conj (.arith s.poly [v] true)
      (.all (.disj (good s P).neg (openOK s (v.rename Nat.succ) (.var 0)))) := by
  unfold read inst polyLocalPred
  simp only [Formula.subst,List.map_cons,List.map_nil,Formula.neg_subst,openOK_subst]
  let σ : Nat→NTerm := fun | 0=>v | i+1=>.var i
  change Formula.conj (.arith s.poly [v] true) (.all (.disj ((good s P).subst (subLift σ)).neg (openOK s (v.rename Nat.succ) (.var 0))))=_
  have h := unarySubstSame (good s P) (goodUnary _ _ hP) (subLift σ) rfl
  rw [h]

theorem polyLocalUnary (s : RuntimeSymbols) (P : Formula) (hP : ∀ n∈P.free,n=0) :
    ∀ n∈(polyLocalPred s P).free,n=0 := by
  intro n hn
  change n∈[0]++bindFree ((good s P).neg.free++(openOK s (.var 1) (.var 0)).free) at hn
  rcases List.mem_append.mp hn with h|h
  · simpa using h
  · have h:=mem_bindFree.mp h
    rcases List.mem_append.mp h with h|h
    · rw [Formula.free_neg] at h
      have hh:=goodUnary s P hP (n+1) h
      omega
    · have e : (openOK s (.var 1) (.var 0)).free=[1,0] := rfl
      rw [e] at h
      simp at h
      omega

def uniformPolyWitness (b : Bool) : WitnessData := .poly (extremum b) truePred .dummy

/-- Even when the witness is parameterized, the selected extremal
assignment is literally the same closed predicate under all shifts. -/
theorem polyExtremalBody (s : RuntimeSymbols) (names ρ : Nat→Formula) (hn : ClosedNames names)
    (C : NamedTy) (hc : C.localType) (hcl : C.closedAt 1) (b : Bool) (v : NTerm) :
    polyFailureBody s C names ρ v (extremum b) truePred .dummy =
      .conj truePred (.conj (good s (localExtremum s names C b)) (openOK s (v.rename Nat.succ) (.var 0)).neg) := by
  unfold polyFailureBody
  rw [structuredGoodRead _ _ hc]
  have he : shiftPred (extremum b)=extremum b := extremumFixed b _
  rw [he]
  have en : shiftPred ∘ names=names := namesParamEq names hn _
  rw [en]
  have e : localPred s names (extendAssignment (extremum b) (shiftPred ∘ ρ)) C=localExtremum s names C b := by
    apply localPredAgree _ _ _ _ _ hc 1 hcl
    intro j hj
    have hz : j=0 := by omega
    subst j; rfl
  rw [e,unaryReadZero _ (goodUnary _ _ (localExtremumUnary s names hn C hc b))]
  rfl

noncomputable def uniformPolyComplete (history : PR 2) (p : PR 3) (s : RuntimeSymbols)
    (names ρ : Nat→Formula) (hn : ClosedNames names)
    (C : NamedTy) (hc : C.localType) (hcl : C.closedAt 1) (b : Bool) (v : NTerm) :
    Derives B (runtimeTruth history p) [(read (polyLocalPred s (localExtremum s names C b)) v).neg]
      (structuredBad s (.all C) names ρ v (uniformPolyWitness b)) := by
  rw [polyLocalRead _ _ (localExtremumUnary s names hn C hc b)]
  unfold uniformPolyWitness
  rw [structuredPoly,polyExtremalBody _ _ _ hn _ hc hcl]
  simp only [Formula.neg,Formula.neg_neg]
  apply mapDisjRight
  apply mapEx
  exact andIntro (theoremIn (.arithmetic eqSymbol [.num 0,.num 0] true (fun env=>(truthEq _ _ _ _).mpr rfl))) (hyp List.mem_cons_self)

noncomputable def uniformPolySoundNeg (history : PR 2) (p : PR 3) (s : RuntimeSymbols)
    (names ρ : Nat→Formula) (hn : ClosedNames names)
    (C : NamedTy) (hc : C.localType) (hcl : C.closedAt 1)
    (b : Bool) (hb : localPolarity 0 b C) (v : NTerm) (W : WitnessData) :
    Derives B (runtimeTruth history p) [structuredBad s (.all C) names ρ v W]
      (read (polyLocalPred s (localExtremum s names C b)) v).neg := by
  rw [polyLocalRead _ _ (localExtremumUnary s names hn C hc b)]
  simp only [Formula.neg,Formula.neg_neg]
  cases W with
  | dummy | arr _ _ _=>
    change Derives B (runtimeTruth history p) [.arith s.poly [v] false] _
    exact orLeft (hyp List.mem_cons_self)
  | poly U K W=>
    rw [structuredPoly]
    apply mapDisjRight
    apply mapEx
    unfold polyFailureBody
    rw [structuredGoodRead _ _ hc]
    have en : shiftPred ∘ names=names := namesParamEq names hn _
    rw [en]
    let P:=localExtremum s names C b
    let E:=read (good s P) (.var 0)
    let Q:=localPred s names (extendAssignment (shiftPred U) (shiftPred ∘ ρ)) C
    let G:=read (good s Q) (.var 0)
    let F:=read (shiftPred K) (.var 0)
    let O:=(openOK s (v.rename Nat.succ) (.var 0)).neg
    let H:=Formula.conj F (.conj G O)
    have h : Derives B (runtimeTruth history p) [H] H := hyp List.mem_cons_self
    have d : Derives B (runtimeTruth history p) [G] E :=
      goodContra s (extremalLower history p s names (shiftPred ∘ ρ) C hc hcl b hb (shiftPred U)) (.var 0) NTerm.var
    have e : E=good s P:=unaryReadZero _ (goodUnary _ _ (localExtremumUnary s names hn C hc b))
    rw [←e]
    exact andIntro (useSequent [G] d (fun q hq=>by
      have he:=List.mem_singleton.mp hq; subst q
      exact andLeft (andRight h))) (andRight (andRight h))

/-- Actual arithmetic dictionary for ∀X.C when C is local, closed
except possibly X, and X occurs in only one variance. This includes
higher local function types, closed previous name constants, and
both covariance and contravariance. -/
noncomputable def uniformPolyAliasProof (history : PR 2) (p : PR 3) (s : RuntimeSymbols)
    (names : Nat→Formula) (hn : ClosedNames names) (i : Nat)
    (C : NamedTy) (hc : C.localType) (hcl : C.closedAt 1)
    (b : Bool) (hb : localPolarity 0 b C)
    (he : names i=polyLocalPred s (localExtremum s names C b)) :
    AliasWitnessProof B (runtimeTruth history p) s names i (.all C) where
  witness:=uniformPolyWitness b
  complete:=fun ρ=>by
    have en : shiftPred ∘ names=names := namesParamEq names hn _
    have ei : shiftPred (names i)=names i := congrFun en i
    rw [en,ei,he]
    exact uniformPolyComplete history p s names (shiftPred ∘ ρ) hn C hc hcl b (.var 0)
  sound:=fun ρ v W Q=>by
    have en : shiftPred ∘ names=names := namesParamEq names hn _
    have ei : shiftPred (names i)=names i := congrFun en i
    rw [en,ei,he]
    let P:=read (polyLocalPred s (localExtremum s names C b)) v
    let G:=structuredBad s (.all C) names ρ v W
    have d : Derives B (runtimeTruth history p) [G] P.neg :=
      uniformPolySoundNeg history p s names ρ hn C hc hcl b hb v W
    exact contradiction (hyp List.mem_cons_self) (weaken (by
      intro q hq; have e:=List.mem_singleton.mp hq; subst q
      exact List.mem_cons_of_mem _ List.mem_cons_self) d)

#print axioms uniformPolyAliasProof
#print axioms uniformPolyComplete

#print axioms extremalLower
end ParameterFreeReaders.Buchholz.ID.Candidates
