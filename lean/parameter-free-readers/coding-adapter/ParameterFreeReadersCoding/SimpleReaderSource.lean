import ParameterFreeReadersCoding.NumeralCandidateRule
import ParameterFreeReadersCoding.PrimitiveCandidateRule
import ParameterFreeReadersCoding.RecCandidateRule
import ParameterFreeReaders.Positive
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn weaken)
variable {B : Bank}
/-- Literal simply typed, arrow-only reader fragment with draw, primitive operations, and numerical recursion.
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
  | prim {Γ c t u} : SimpleTyped Γ t .nat → SimpleTyped Γ u .nat → SimpleTyped Γ (.prim c t u) .nat
  | recur {Γ A n z st} : SimpleTyped Γ n .nat → SimpleTyped Γ z A → SimpleTyped Γ st (.arr .nat (.arr A A)) → SimpleTyped Γ (.recur n z st) A
  | lam {Γ A C t} : SimpleTyped (A::Γ) t C → SimpleTyped Γ (.lam t) (.arr A C)
  | app {Γ A C f x} : SimpleTyped Γ f (.arr A C) → SimpleTyped Γ x A → SimpleTyped Γ (.app f x) C

theorem SimpleTyped.accepted {Γ : List SimpleTy} {t : ParameterFreeReaders.Term} {A : SimpleTy} (d : SimpleTyped Γ t A) :
    PositiveTyped [] (Γ.map SimpleTy.named) t A.named := by
  induction d with
  | @var Γ j A h=>exact .var (by simp [List.getElem?_map,h]) ⟨A.general,A.noNames⟩
  | num=>exact .num
  | draw=>exact .draw
  | prim _ _ ih₁ ih₂=>exact .prim ih₁ ih₂
  | @recur Γ A n z st dn dz ds ihn ihz ihs=>exact .recur A.localType ⟨A.general,A.noNames⟩ ihn ihz ihs
  | @lam Γ A C t d ih=>exact .lam A.localType ⟨A.general,A.noNames⟩ ih
  | app _ _ ih₁ ih₂=>exact .app ih₁ ih₂

/-- Concrete structural source compiler for all fixed simply typed
lambda/application readers with numeric draw, PR operations, and Rec, including arbitrarily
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
  | @SimpleTyped.prim Γ c t u d₁ d₂=>fun e ρ=>by
    have h₁:=SimpleTyped.source history p i hB hi d₁ e ρ
    have h₂:=SimpleTyped.source history p i hB hi d₂ e ρ
    let P := comp s (numeralPred s) (.num (Numeric.termCode t)) e ρ
    let Q := comp s (numeralPred s) (.num (Numeric.termCode u)) e ρ
    apply useSequent [P,Q] (primFundamentalCore history p i c (Numeric.termCode t) (Numeric.termCode u) e ρ hB hi)
    intro a ha
    by_cases he : a=P
    · subst a; exact h₁
    · have hq : a=Q := by simp only [List.mem_cons,List.not_mem_nil,or_false] at ha; exact ha.resolve_left he
      subst a; exact h₂
  | @SimpleTyped.recur Γ A n z st dn dz ds=>fun e ρ=>by
    have hn:=SimpleTyped.source history p i hB hi dn e ρ
    have hz:=SimpleTyped.source history p i hB hi dz e ρ
    have hs:=SimpleTyped.source history p i hB hi ds e ρ
    let P := comp s (numeralPred s) (.num (Numeric.termCode n)) e ρ
    let Q := comp s (A.pred s) (.num (Numeric.termCode z)) e ρ
    let R := comp s (stepCandidate s (A.pred s)) (.num (Numeric.termCode st)) e ρ
    apply useSequent [P,Q,R] (recFundamentalCore history p i (Numeric.termCode n) (Numeric.termCode z) (Numeric.termCode st) (A.pred s) e ρ hB hi)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    by_cases he : a=P
    · subst a; exact hn
    · have h:=ha.resolve_left he
      by_cases he' : a=Q
      · subst a; exact hz
      · have hR:=h.resolve_left he'; subst a; exact hs
termination_by structural d

#print axioms SimpleTyped.source
#print axioms SimpleTyped.accepted
end ParameterFreeReaders.Buchholz.ID.Candidates
