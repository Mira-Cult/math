import ParameterFreeReaders.BuchholzIDEquality
import ParameterFreeReaders.NamedTypes
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates

/-- Numerical relation symbols for the actual runtime coding. Their
interpretations will be the exact primitive-recursive graph predicates.
The distinguished row contains accessible configurations. -/
structure RuntimeSymbols where
  stepRow : Nat
  numeral : Nat
  lambda : Nat
  poly : Nat
  ret : Nat -- graph (value,stack,configuration)
  call : Nat -- graph (function,arg,stack,configuration)
  eval : Nat -- graph (term,environment,stack,configuration)
  openCall : Nat -- graph (polyValue,stack,configuration)

/-- Interpret an arbitrary unary predicate template at a term in a
new context. Slot zero is the argument; old parameter i+1 receives ρ i. -/
def inst (C : Formula) (t : NTerm) (ρ : Nat→NTerm) : Formula :=
  C.subst (fun | 0=>t | i+1=>ρ i)

theorem inst_subst (C : Formula) (t : NTerm) (ρ σ : Nat→NTerm) :
    (inst C t ρ).subst σ=inst C (t.subst σ) (fun i=>(ρ i).subst σ) := by
  rw [inst,Formula.subst_comp,inst]
  congr 1
  funext i; cases i <;> rfl

/-- Same ambient parameter slots after introducing k localPred binders. -/
def env (k : Nat) (i : Nat) : NTerm := .var (k+i)

def retOK (s : RuntimeSymbols) (v k : NTerm) : Formula :=
  .all (.disj (.arith s.ret [v.rename Nat.succ,k.rename Nat.succ,.var 0] false)
    (.row s.stepRow (.var 0) true))

def callOK (s : RuntimeSymbols) (v a k : NTerm) : Formula :=
  .all (.disj (.arith s.call [v.rename Nat.succ,a.rename Nat.succ,k.rename Nat.succ,.var 0] false)
    (.row s.stepRow (.var 0) true))

def evalOK (s : RuntimeSymbols) (t e k : NTerm) : Formula :=
  .all (.disj (.arith s.eval [t.rename Nat.succ,e.rename Nat.succ,k.rename Nat.succ,.var 0] false)
    (.row s.stepRow (.var 0) true))

def openOK (s : RuntimeSymbols) (v k : NTerm) : Formula :=
  .all (.disj (.arith s.openCall [v.rename Nat.succ,k.rename Nat.succ,.var 0] false)
    (.row s.stepRow (.var 0) true))

/-- Good(C,k) as a unary stack predicate, with all original candidate
parameters unchanged above the new stack binder. -/
def good (s : RuntimeSymbols) (C : Formula) : Formula :=
  .all (.disj (inst C (.var 0) (env 2)).neg (retOK s (.var 0) (.var 1)))

/-- Local arrow candidate. Every quantifier here is numerical; no
universal quantification over a set is hidden behind a symbol. -/
def arrow (s : RuntimeSymbols) (A B : Formula) : Formula :=
  .conj (.arith s.lambda [.var 0] true)
    (.all (.disj (inst A (.var 0) (env 2)).neg
      (.all (.disj (inst (good s B) (.var 0) (env 3)).neg
        (callOK s (.var 2) (.var 1) (.var 0))))))

/-- Computation candidate on a literal term/environment pair. The
parameters shared by template C are placed by the given assignment. -/
def comp (s : RuntimeSymbols) (C : Formula) (t e : NTerm) (ρ : Nat→NTerm) : Formula :=
  .all (.disj (inst (good s C) (.var 0) (fun i=>(ρ i).rename Nat.succ)).neg
    (evalOK s (t.rename Nat.succ) (e.rename Nat.succ) (.var 0)))

/-- Fixed localPred type interpretation. The .all case is a totalization
outside the admitted localPred grammar and is never used on actual localPred types. -/
def localPred (s : RuntimeSymbols) (names ρ : Nat→Formula) : NamedTy→Formula
  | .nat=>.arith s.numeral [.var 0] true
  | .var i=>ρ i
  | .named i=>names i
  | .arr a b=>arrow s (localPred s names ρ a) (localPred s names ρ b)
  | .all _=>.arith s.numeral [] false

theorem local_subst (s : RuntimeSymbols) (names ρ : Nat→Formula) (a : NamedTy)
    (ha : a.localType) (σ : Nat→NamedTy) :
    localPred s names ρ (a.subst σ)=localPred s names (fun i=>localPred s names ρ (σ i)) a := by
  induction a with
  | nat | var | named => rfl
  | arr a b ia ib =>
    simp only [NamedTy.localType] at ha
    simp only [NamedTy.subst,localPred,ia ha.1,ib ha.2]
  | all b => exact False.elim ha

theorem local_rename (s : RuntimeSymbols) (names ρ : Nat→Formula) (a : NamedTy)
    (ha : a.localType) (f : Nat→Nat) :
    localPred s names ρ (a.rename f)=localPred s names (ρ ∘ f) a := by
  induction a with
  | nat | var | named => rfl
  | arr a b ia ib =>
    simp only [NamedTy.localType] at ha
    simp only [NamedTy.rename,localPred,ia ha.1,ib ha.2]
  | all b => exact False.elim ha

#print axioms inst_subst
#print axioms local_subst
#print axioms local_rename
end ParameterFreeReaders.Buchholz.ID.Candidates
