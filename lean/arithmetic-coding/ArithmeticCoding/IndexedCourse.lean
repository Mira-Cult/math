import ArithmeticCoding.Word
set_option autoImplicit false
namespace Aperture.Code
open Bridge Batch KB

/-- Course-of-values primitive recursion. The state is the actual
reversed word of all previously computed values, using the shared
primitive-recursive word operations. -/
def valueTable (step : PR 2) : Nat → List Nat
  | 0 => []
  | n+1 => test step n (pack (valueTable step n)) :: valueTable step n

def tablePR (step : PR 2) : PR 1 :=
  .recN .zero (inc (pair (two step (.proj 1) (.proj 0)) (.proj 0)))

def lookupPrev {n : Nat} (state time key : PR n) : PR n :=
  hd (two (iterate tails) (sub (one pred time) key) state)

theorem tablePRExact (step : PR 2) (n : Nat) :
    unary (tablePR step) n=pack (valueTable step n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (inc (pair (two step (.proj 1) (.proj 0)) (.proj 0)) : PR 2).eval
      (cons (unary (tablePR step) n) (cons n Fin.elim0)) = _
    rw [runInc,runPair,runTwo,ih]
    rfl

theorem valueTableLength (step : PR 2) (n : Nat) : (valueTable step n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [valueTable,ih]

theorem valueTableLookup (step : PR 2) (n k : Nat) (h : k<n) :
    (valueTable step n)[n-1-k]? = some (test step k (pack (valueTable step k))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=k
    · subst n; simp [valueTable]
    · have h' : k<n := by omega
      have eq : n+1-1-k=(n-1-k)+1 := by omega
      rw [eq]
      exact ih h'

theorem headPack (w : Word) : (decode (pack w-1)).1 = w.headD 0 := by
  cases w <;> simp [pack,decode,decoded]

theorem lookupPrevExact {n : Nat} (state time key : PR n) (xs) :
    (lookupPrev state time key).eval xs =
      ((unpack (state.eval xs))[(time.eval xs-1-key.eval xs)]?).getD 0 := by
  rw [lookupPrev,runHd,runTwo,runSub,runOne,runPred]
  have e := dropCode (time.eval xs-1-key.eval xs) (unpack (state.eval xs))
  rw [pack_unpack] at e
  rw [e,headPack]
  have hd (w : List Nat) : w.headD 0=(w[0]?).getD 0 := by cases w <;> rfl
  rw [hd]
  simp [List.getElem?_drop]

theorem lookupPrevValue {n : Nat} (state time key : PR n) (xs) (step : PR 2)
    (h : state.eval xs=pack (valueTable step (time.eval xs)))
    (hk : key.eval xs<time.eval xs) :
    (lookupPrev state time key).eval xs =
      test step (key.eval xs) (pack (valueTable step (key.eval xs))) := by
  rw [lookupPrevExact,h,unpack_pack,valueTableLookup _ _ _ hk]
  rfl

def coursePR (step : PR 2) : PR 1 :=
  hd (one (tablePR step) (inc (.proj 0)))

theorem coursePRExact (step : PR 2) (n : Nat) :
    unary (coursePR step) n=test step n (pack (valueTable step n)) := by
  unfold unary coursePR
  rw [runHd,runOne,runInc]
  change (decode (unary (tablePR step) (n+1)-1)).1=_
  rw [tablePRExact,headPack]
  rfl

#print axioms lookupPrevValue
#print axioms coursePRExact
end Aperture.Code