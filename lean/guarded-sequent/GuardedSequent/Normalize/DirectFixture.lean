import GuardedSequent.Normalize.DirectNormalizer
/-! A principal impredicative cut. Put z : s and P,R,S : s+1.
    B := ∀ P. P z                    W := λx:s. ∀P. P x
    cut := ∀ P. P z → P z            consumer instantiates P by W.
The output B ⊢ R z ∧ S z must perform two distinct instantiations.
The witness W quantifies over its own sort. -/
namespace RichGentzen.Direct.Fixture
open Signed

def z (s : Nat) := E.p s 0
def test (s : Nat) := E.ap (.slot 0) (z s)
def body (s : Nat) := E.all (s+1) (.ap (.slot 0) (.slot 1))
def W (s : Nat) := E.abs s (body s)
def atom (s j : Nat) := E.ap (.p (s+1) j) (z s)
def C (s : Nat) : Br :=
  [pos (.all (s+1) (test s)),neg (.conj (atom s 0) (atom s 1))]
def taut (s : Nat) := E.arr (test s) (test s)

def producer (s i : Nat) : CutTree :=
  let b := atom s i
  .fresh (s+1) (taut s) i
    (.notF (.conj b (.neg b)) (.andT b (.neg b) (.notT b (.clash (.p (s+1) i) (z s)))))

def inst (s j : Nat) : CutTree :=
  let t := E.p (s+1) j
  .allT (s+1) (test s) t (.clash t (z s))

def consumer (s : Nat) : CutTree :=
  let b := E.ap (W s) (z s)
  .allT (s+1) (taut s) (W s)
    (.notT (.conj b (.neg b)) (.andF b (.neg b)
      (.betaF s (body s) (z s) (.fresh (s+1) (test s) 2 (inst s 2)))
      (.notF b (.betaT s (body s) (z s)
        (.andF (atom s 0) (atom s 1) (inst s 0) (inst s 1))))))

def input (s : Nat) (i := 2) : CutTree :=
  .cut (.all (s+1) (taut s)) (producer s i) (consumer s)

theorem valid : (input 1).audit 3 (C 1) = true := by decide
theorem captureRejected : (input 1 1).audit 3 (C 1) = false := by decide
theorem wrongGrade : (input 1).audit 2 (C 1) = false := by decide


def arm (s j : Nat) : Tree :=
  let t := E.p (s+1) j
  .allT (s+1) (test s) t (.clash t (z s))

def result (s : Nat) : Tree := .andF (atom s 0) (atom s 1) (arm s 0) (arm s 1)

theorem depth58 : normalizeFor 58 (C 1) (input 1) = none := by rfl
theorem depth59 : normalizeFor 59 (C 1) (input 1) = some (result 1) := by rfl
theorem printed : normalize valid = result 1 := agrees valid depth59
theorem output : (result 1).audit 3 (C 1) = true := by decide

#eval compile 3 (C 1) (input 1)
#print axioms valid
#print axioms captureRejected
#print axioms wrongGrade
#print axioms depth58
#print axioms depth59
#print axioms printed
#print axioms output
end RichGentzen.Direct.Fixture
