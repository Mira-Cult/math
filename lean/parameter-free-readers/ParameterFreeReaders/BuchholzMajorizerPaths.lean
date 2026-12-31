import ParameterFreeReaders.BuchholzRestrictedPaths

namespace ParameterFreeReaders.Buchholz

def oneTerm : Term := D 0 .zero

def numeralWord (n : Nat) : Term := rawRepeat 0 .zero n

/-- The high distinguished branches descend through the finite indices
and stop at D₀1, where arbitrary positive numeral branches are available. -/
def highToSeed : (μ : Nat) → RestrictedPath (D (μ+1) .zero) (highSeed 0)
  | 0 => .step (defaultRestricted (by intro h;cases h)) (.same _)
  | μ+1 => .step (defaultRestricted (by intro h;cases h)) (highToSeed μ)

def highToOne (i : Nat) : RestrictedPath (D i .zero) oneTerm :=
  match i with
  | 0 => .same _
  | μ+1 => (highToSeed μ).join (.step (defaultRestricted (by intro h;cases h)) (.same _))

/-- Any nonempty raw term reaches the single numeral 1 by actual
restricted branches, not by searching for a smaller term. -/
def rawToOne (t : Term) (ht : t≠.zero) : RestrictedPath t oneTerm :=
  match t with
  | .zero => False.elim (ht rfl)
  | .cons i a u =>
    ((deleteRestricted u).concat (D i a)).join ((deleteRestricted a).wrap i) |>.join (highToOne i)

def numericSeedBranch (n : Nat) : RestrictedStep (highSeed 0) (numeralWord (n+1)) where
  index := .num n
  admitted := trivial
  highFixed μ h := by cases h
  target := by simp [highSeed,D,fundBranch,fundDomain,numeralWord,FundIndex.number]

/-- Every positive high principal reaches any requested numeral.
The zero case just uses the total raw deletion recursion. -/
def highToNumeral (i : Nat) (hi : 0<i) (a : Term) (n : Nat) :
    RestrictedPath (D i a) (numeralWord n) :=
  match n with
  | 0 => deleteRestricted _
  | n+1 =>
    match i with
    | 0 => False.elim ((Nat.lt_irrefl 0) hi)
    | μ+1 => ((deleteRestricted a).wrap (μ+1)).join
        ((highToSeed μ).join (.step (numericSeedBranch n) (.same _)))

theorem rawRepeatAppendOne (i : Nat) (a : Term) (k : Nat) :
    rawConcat (rawRepeat i a k) (D i a)=rawRepeat i a (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rawRepeat,rawConcat,ih]

/-- The exact repetition majorizer path (R) in Article 6 Appendix A:
if B=Dν(Dν0), then B·(k+1) reaches B·k+n for every n. -/
def repetitionMajorizerPath (ν : Nat) (hν : 0<ν) (k n : Nat) :
    RestrictedPath (rawRepeat ν (D ν .zero) (k+1))
      (rawConcat (rawRepeat ν (D ν .zero) k) (numeralWord n)) :=
  rawRepeatAppendOne ν (D ν .zero) k ▸
    ((highToNumeral ν hν (D ν .zero) n).concat (rawRepeat ν (D ν .zero) k))

#print axioms rawToOne
#print axioms highToNumeral
#print axioms repetitionMajorizerPath

end ParameterFreeReaders.Buchholz
