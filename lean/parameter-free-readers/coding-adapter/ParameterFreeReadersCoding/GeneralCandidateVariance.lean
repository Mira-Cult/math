import ParameterFreeReadersCoding.UniformPolymorphicAlias
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives imp hyp weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Variance is tracked through numerical-independent type binders. -/
def generalPolar (i : Nat) (b : Bool) : NamedTy→Bool
  | .nat | .named _=>true
  | .var j=>j != i || b
  | .arr a c=>generalPolar i (!b) a && generalPolar i b c
  | .all C=>generalPolar (i+1) b C

/-- Every bound type variable has a uniform variance, but different
binders may independently be covariant or contravariant. -/
def uniformlyBound : NamedTy→Prop
  | .nat | .var _ | .named _=>True
  | .arr a c=>uniformlyBound a ∧ uniformlyBound c
  | .all C=>(generalPolar 0 true C=true ∨ generalPolar 0 false C=true) ∧ uniformlyBound C

/-- Polymorphic value candidate with arbitrary ambient numerical
parameters; the selected candidate P is not required to be closed. -/
def polyPred (s : RuntimeSymbols) (P : Formula) : Formula :=
  .conj (.arith s.poly [.var 0] true)
    (.all (.disj (inst (good s P) (.var 0) (env 2)).neg (openOK s (.var 1) (.var 0))))

theorem instPoly (s : RuntimeSymbols) (P : Formula) (v : NTerm) (ρ : Nat→NTerm) :
    inst (polyPred s P) v ρ=.conj (.arith s.poly [v] true)
      (.all (.disj (inst (good s P) (.var 0) (shiftAssignment ρ)).neg (openOK s (v.rename Nat.succ) (.var 0)))) := by
  let f : Nat→NTerm := fun | 0=>v | i+1=>ρ i
  have h : (fun n=>(match n with | 0=>NTerm.var 0 | i+1=>env 2 i).subst (subLift f)) =
    (fun | 0=>NTerm.var 0 | i+1=>shiftAssignment ρ i) := by
      funext n; cases n with
      | zero=>rfl
      | succ n=>simp only [env,NTerm.subst]; rw [show 2+n=n+1+1 by omega]; rfl
  unfold polyPred
  simp only [inst,Formula.subst,Formula.neg_subst,List.map_cons,List.map_nil,openOK_subst]
  change Formula.conj (.arith s.poly [v] true)
    (.all (.disj ((inst (good s P) (.var 0) (env 2)).subst (subLift f)).neg (openOK s (v.rename Nat.succ) (.var 0))))=_
  unfold inst
  rw [Formula.subst_comp]
  exact congrArg (fun g=>Formula.conj (.arith s.poly [v] true) (.all (.disj ((good s P).subst g).neg (openOK s (v.rename Nat.succ) (.var 0))))) h

theorem polyPredParam (s : RuntimeSymbols) (P : Formula) (σ : Nat→NTerm) :
    paramSubst (polyPred s P) σ=polyPred s (paramSubst P σ) := by
  unfold polyPred paramSubst
  simp only [Formula.subst,List.map_cons,List.map_nil,Formula.neg_subst,inst_subst,openOK_subst]
  change Formula.conj (.arith s.poly [.var 0] true)
    (.all (.disj (inst (good s P) (.var 0) (fun i=>(env 2 i).subst (liftN 2 σ))).neg
      (openOK s (.var 1) (.var 0))))=_
  rw [instEnvParam,good_param]
  rfl

def polyPredMono (s : RuntimeSymbols) {A C : Formula} (d : InstImp B truth A C) :
    InstImp B truth (polyPred s A) (polyPred s C) := by
  intro v ρ
  rw [instPoly,instPoly]
  apply mapConjRight
  apply mapAll
  apply mapDisjLeft
  exact impliesContra (goodContra s d (.var 0) (shiftAssignment ρ))

/-- Independently chosen extremal candidates at every uniformly
variant binder. No analytic row is introduced. -/
def generalPred (s : RuntimeSymbols) (names ρ : Nat→Formula) : NamedTy→Formula
  | .nat=>.arith s.numeral [.var 0] true
  | .var i=>ρ i
  | .named i=>names i
  | .arr A C=>arrow s (generalPred s names ρ A) (generalPred s names ρ C)
  | .all C=>polyPred s (generalPred s names (extendAssignment (extremum (generalPolar 0 true C)) ρ) C)

theorem generalPredLocal (s : RuntimeSymbols) (names ρ : Nat→Formula) (A : NamedTy) (ha : A.localType) :
    generalPred s names ρ A=localPred s names ρ A := by
  induction A with
  | nat | var | named=>rfl
  | arr A C ihA ihC=>simp only [generalPred,localPred,ihA ha.1,ihC ha.2]
  | all C=>exact False.elim ha

theorem generalPredParam (s : RuntimeSymbols) (names ρ : Nat→Formula) (A : NamedTy)
    (σ : Nat→NTerm) :
    paramSubst (generalPred s names ρ A) σ =
      generalPred s (fun i=>paramSubst (names i) σ) (fun i=>paramSubst (ρ i) σ) A := by
  induction A generalizing ρ with
  | nat | var | named=>rfl
  | arr A C ihA ihC=>simp only [generalPred,arrow_param,ihA,ihC]
  | all C ih=>
    simp only [generalPred,polyPredParam,ih]
    congr 2
    funext i; cases i with
    | zero=>exact extremumFixed _ _
    | succ i=>rfl

theorem generalPredAgree (s : RuntimeSymbols) (names ρ τ : Nat→Formula) (A : NamedTy)
    (k : Nat) (hc : A.closedAt k) (he : ∀ i<k,ρ i=τ i) :
    generalPred s names ρ A=generalPred s names τ A := by
  induction A generalizing k ρ τ with
  | nat | named=>rfl
  | var i=>exact he i hc
  | arr A C ihA ihC=>simp only [generalPred,ihA _ _ _ hc.1 he,ihC _ _ _ hc.2 he]
  | all C ih=>
    simp only [generalPred]
    apply congrArg (polyPred s)
    apply ih _ _ (k+1) hc
    intro i hi
    cases i with
    | zero=>rfl
    | succ i=>exact he i (by omega)

noncomputable def generalVariance (s : RuntimeSymbols) (names ρ τ : Nat→Formula) (i : Nat)
    (he : ∀ j,j≠i→ρ j=τ j) (d : InstImp B truth (ρ i) (τ i)) (A : NamedTy)
    (b : Bool) (h : generalPolar i b A=true) :
    if b then InstImp B truth (generalPred s names ρ A) (generalPred s names τ A)
    else InstImp B truth (generalPred s names τ A) (generalPred s names ρ A) := by
  induction A generalizing b i ρ τ with
  | nat | named=>cases b <;> exact instImpRefl _
  | var j=>
    by_cases eq : j=i
    · subst j
      have hb : b=true := by simpa [generalPolar] using h
      subst b; exact d
    · simp only [generalPred,he j eq]
      cases b <;> exact instImpRefl _
  | arr A C ihA ihC=>
    have hh : generalPolar i (!b) A=true ∧ generalPolar i b C=true := by simpa [generalPolar] using h
    have ha:=ihA ρ τ i he d (!b) hh.1
    have hc:=ihC ρ τ i he d b hh.2
    cases b <;> exact arrowVariance s ha hc
  | all C ih=>
    let E:=extremum (generalPolar 0 true C)
    have h' : ∀ j,j≠i+1→extendAssignment E ρ j=extendAssignment E τ j := by
      intro j hj; cases j with
      | zero=>rfl
      | succ j=>exact he j (by omega)
    have dd := ih (extendAssignment E ρ) (extendAssignment E τ) (i+1) h' d b h
    cases b <;> exact polyPredMono s dd

#print axioms generalPredParam
#print axioms generalVariance
end ParameterFreeReaders.Buchholz.ID.Candidates
