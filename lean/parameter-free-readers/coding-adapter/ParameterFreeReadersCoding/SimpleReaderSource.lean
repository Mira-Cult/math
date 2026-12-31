import ParameterFreeReadersCoding.LocalEnvironment
import ParameterFreeReaders.Positive
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn weaken)
variable {B : Bank}

def numeralPred (s : RuntimeSymbols) : Formula := .arith s.numeral [.var 0] true

theorem numeralPredAt (i : Nat) (v : NTerm) (ρ : Nat→NTerm) : inst (numeralPred (codedRuntimeSymbols i)) v ρ=.arith 1 [v] true := rfl

theorem goodNumeralAt (i : Nat) (k : NTerm) (ρ : Nat→NTerm) :
    inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) k ρ=goodNatAt i k := by
  rw [instGood,numeralPredAt]; rfl

/-- Literal source numeral computation rule. -/
def numeralFundamental (history : PR 2) (p : PR 3) (i n : Nat) (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [] (comp (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i)) (.num (pack [1,n])) e ρ) := by
  let s := codedRuntimeSymbols i
  apply compIntro s (numeralPred s) (.num (pack [1,n])) e ρ []
  let Γ : Sequent := [inst (good s (numeralPred s)) (.var 0) (shiftAssignment ρ)]
  change Derives B (runtimeTruth history p) Γ (evalOK s (.num (pack [1,n])) (e.rename Nat.succ) (.var 0))
  have hk : Derives B (runtimeTruth history p) Γ (inst (good s (numeralPred s)) (.var 0) (shiftAssignment ρ)) := hyp List.mem_cons_self
  have hv : Derives B (runtimeTruth history p) Γ (inst (numeralPred s) (.num (pack [0,n])) (shiftAssignment ρ)) := by
    rw [numeralPredAt]
    apply theoremIn
    apply StandardProof.arithmetic
    intro env
    change runtimeTruth history p 1 [pack [0,n]]=true
    rw [truthNumeral]; simp [unpack_pack]
  have hr := goodElim s (numeralPred s) (.var 0) (.num (pack [0,n])) (shiftAssignment ρ) Γ hk hv
  exact useBack [] (numeralBack history p i n hB hi (e.rename Nat.succ) (.var 0)) hr (fun a h=>False.elim (List.not_mem_nil h))

def drawCompFundamental (history : PR 2) (p : PR 3) (i : Nat) (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [] (comp (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i)) (.num (pack [6])) e ρ) := by
  apply compIntro
  rw [goodNumeralAt]
  have d:=drawFundamental (B:=B) history p i hB hi (e.rename Nat.succ) (.var 0)
  exact .weaken (by simp [Sequent.Sub,NTerm.rename]) d

/-- Literal simply typed, non-recursive reader fragment with draw.
The program syntax is the original reader syntax, not a replacement
interpreter or a list of proofs. -/
inductive SimpleTy where
  | nat
  | arr (a b : SimpleTy)
  deriving DecidableEq

def SimpleTy.named : SimpleTy→NamedTy
  | .nat=>.nat
  | .arr a b=>.arr a.named b.named

theorem SimpleTy.localType (A : SimpleTy) : A.named.localType := by induction A <;> simp_all [SimpleTy.named,NamedTy.localType]
theorem SimpleTy.general (A : SimpleTy) : A.named.general := by induction A <;> simp_all [SimpleTy.named,NamedTy.general,SimpleTy.localType]
theorem SimpleTy.noNames (A : SimpleTy) : A.named.namesBelow 0 := by induction A <;> simp_all [SimpleTy.named,NamedTy.namesBelow]

def SimpleTy.pred (s : RuntimeSymbols) : SimpleTy→Formula
  | .nat=>numeralPred s
  | .arr a b=>arrow s (a.pred s) (b.pred s)

inductive SimpleTyped : List SimpleTy→ParameterFreeReaders.Term→SimpleTy→Type where
  | var {Γ j A} : Γ[j]?=some A → SimpleTyped Γ (.var j) A
  | num {Γ} (n : Nat) : SimpleTyped Γ (.num n) .nat
  | draw {Γ} : SimpleTyped Γ .draw .nat
  | lam {Γ A C t} : SimpleTyped (A::Γ) t C → SimpleTyped Γ (.lam t) (.arr A C)
  | app {Γ A C f x} : SimpleTyped Γ f (.arr A C) → SimpleTyped Γ x A → SimpleTyped Γ (.app f x) C

theorem SimpleTyped.accepted {Γ : List SimpleTy} {t : ParameterFreeReaders.Term} {A : SimpleTy} (d : SimpleTyped Γ t A) :
    PositiveTyped [] (Γ.map SimpleTy.named) t A.named := by
  induction d with
  | @var Γ j A h=>exact .var (by simp [List.getElem?_map,h]) ⟨A.general,A.noNames⟩
  | num=>exact .num
  | draw=>exact .draw
  | @lam Γ A C t d ih=>exact .lam A.localType ⟨A.general,A.noNames⟩ ih
  | app _ _ ih₁ ih₂=>exact .app ih₁ ih₂

/-- Concrete structural source compiler for all fixed simply typed
lambda/application readers with numeric draw, including arbitrarily
high finite arrow types. Each constructor returns finite proof data. -/
def SimpleTyped.source (history : PR 2) (p : PR 3) (i : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    {Γ : List SimpleTy} {t : ParameterFreeReaders.Term} {A : SimpleTy} (d : SimpleTyped Γ t A) :
    (e : NTerm) → (ρ : Nat→NTerm) →
    Derives B (runtimeTruth history p) (envRoster (Γ.map (fun a=>a.pred (codedRuntimeSymbols i))) e ρ)
      (comp (codedRuntimeSymbols i) (A.pred (codedRuntimeSymbols i)) (.num (Numeric.termCode t)) e ρ) :=
  let s:=codedRuntimeSymbols i
  match d with
  | @SimpleTyped.var Γ j A h=>fun e ρ=>by
    apply weaken _ (variableFundamentalCore history p i j (A.pred s) e ρ hB hi)
    intro q hq
    have e' : q=entry j (A.pred s) e ρ := List.mem_singleton.mp hq
    subst q
    exact envRosterMember j _ _ _ _ (by simp [List.getElem?_map,h,s])
  | .num n=>fun e ρ=>
    weaken (by intro q hq; exact False.elim (List.not_mem_nil hq)) (numeralFundamental history p i n e ρ hB hi)
  | .draw=>fun e ρ=>
    weaken (by intro q hq; exact False.elim (List.not_mem_nil hq)) (drawCompFundamental history p i e ρ hB hi)
  | @SimpleTyped.lam Γ A C t d=>fun e ρ=>by
    have hBody := bodyHypFrom history p i (Numeric.termCode t) (A.pred s) (C.pred s) (Γ.map (fun a=>a.pred s)) e ρ
      (fun e' ρ'=>SimpleTyped.source history p i hB hi d e' ρ')
    apply useSequent [bodyHyp s (A.pred s) (C.pred s) (Numeric.termCode t) e ρ]
      (lambdaFundamentalCore history p i (Numeric.termCode t) (A.pred s) (C.pred s) e ρ hB hi)
    intro a ha; have e':=List.mem_singleton.mp ha; subst a; exact hBody
  | @SimpleTyped.app Γ A C f x d₁ d₂=>fun e ρ=>by
    have h₁:=SimpleTyped.source history p i hB hi d₁ e ρ
    have h₂:=SimpleTyped.source history p i hB hi d₂ e ρ
    let P := comp s (arrow s (A.pred s) (C.pred s)) (.num (Numeric.termCode f)) e ρ
    let Q := comp s (A.pred s) (.num (Numeric.termCode x)) e ρ
    apply useSequent [P,Q] (appFundamentalCore history p i (Numeric.termCode f) (Numeric.termCode x) (A.pred s) (C.pred s) e ρ hB hi)
    intro a ha
    by_cases he : a=P
    · subst a; exact h₁
    · have hq : a=Q := by simp only [List.mem_cons,List.not_mem_nil,or_false] at ha; exact ha.resolve_left he
      subst a; exact h₂
termination_by structural d

#print axioms SimpleTyped.source
#print axioms SimpleTyped.accepted
end ParameterFreeReaders.Buchholz.ID.Candidates
