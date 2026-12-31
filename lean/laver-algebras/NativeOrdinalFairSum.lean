import Std
universe u

namespace NativeOrdinalFairSum
set_option maxHeartbeats 600000
def repeatAdd {A : Type u} (zero : A) (add : A→A→A) (a : A) : Nat→A
  | 0=>zero
  | n+1=>add (repeatAdd zero add a n) a
/-- Only the indicated ordinary ordinal arithmetic laws are assumed.
    In particular no fair-sum identity or compilation theorem is a field.
    A concrete countable-ordinal carrier satisfies this interface. -/
structure OrdinalOps (A : Type u) where
  le : A→A→Prop
  lt : A→A→Prop
  zero : A
  add : A→A→A
  succ : A→A
  pow : A→A
  sup : (Nat→A)→A
  leRefl : ∀ a,le a a
  leTrans : ∀ {a b c},le a b→le b c→le a c
  leAnti : ∀ {a b},le a b→le b a→a=b
  ltLe : ∀ {a b},lt a b→le a b
  leLt : ∀ {a b c},le a b→lt b c→lt a c
  ltLeTrans : ∀ {a b c},lt a b→le b c→lt a c
  zeroMin : ∀ a,le zero a
  succStrict : ∀ a,lt a (succ a)
  succLeast : ∀ {a b},lt a b→le (succ a) b
  addPositive : ∀ {a b},lt zero b→lt a (add a b)
  zeroAdd : ∀ a,add zero a=a
  addZero : ∀ a,add a zero=a
  addAssoc : ∀ a b c,add (add a b) c=add a (add b c)
  addMono : ∀ {a b c d},le a b→le c d→le (add a c) (add b d)
  powZero : pow zero=succ zero
  addOne : ∀ a,add a (succ zero)=succ a
  powPositive : ∀ a,lt zero (pow a)
  powStrict : ∀ {a b},lt a b→lt (pow a) (pow b)
  powAddClosed : ∀ {rho a b},lt a (pow rho)→lt b (pow rho)→lt (add a b) (pow rho)
  supUpper : ∀ f i,le (f i) (sup f)
  supLeast : ∀ {f a},(∀ i,le (f i) a)→le (sup f) a
  addSup : ∀ a f,add a (sup f)=sup (fun i=>add a (f i))
  powSup : ∀ f,pow (sup f)=sup (fun i=>pow (f i))
  powSuccRepeat : ∀ a,pow (succ a)=sup (repeatAdd zero add (pow a))
variable {A : Type u} (O : OrdinalOps A)
def prefixSum (v : Nat→A) : Nat→A
  | 0=>O.zero
  | n+1=>O.add (prefixSum v n) (v n)
def stage (seed : A) (v : Nat→A) : Nat→A
  | 0=>seed
  | n+1=>O.add (stage seed v n) (v n)
theorem prefixSuccMono (v : Nat→A) (n : Nat) : O.le (prefixSum O v n) (prefixSum O v (n+1)) := by
  have h:=O.addMono (O.leRefl (prefixSum O v n)) (O.zeroMin (v n))
  rw [O.addZero] at h
  exact h
theorem prefixMono (v : Nat→A) {n m : Nat} (h:n≤m) : O.le (prefixSum O v n) (prefixSum O v m) := by
  induction m with
  | zero=>
    have e:n=0:=by omega
    subst n;exact O.leRefl _
  | succ m ih=>
    by_cases e:n=m+1
    · subst n;exact O.leRefl _
    · exact O.leTrans (ih (by omega)) (prefixSuccMono O v m)
theorem stageAsPrefix (a : A) (v : Nat→A) (n : Nat) :
    stage O a v n=O.add a (prefixSum O v n) := by
  induction n with
  | zero=>exact (O.addZero _).symm
  | succ n ih=>simp [stage,prefixSum,ih,O.addAssoc]
def sourceRank (beta : Nat→A) : A := O.sup (fun i=>O.succ (beta i))
theorem betaBelow (beta : Nat→A) (i : Nat) : O.lt (beta i) (sourceRank O beta) :=
  O.ltLeTrans (O.succStrict _) (O.supUpper (fun j=>O.succ (beta j)) i)
theorem sourcePositive (beta : Nat→A) : O.lt O.zero (sourceRank O beta) :=
  O.leLt (O.zeroMin (beta 0)) (betaBelow O beta 0)
theorem prefixUpper (v : Nat→A) (rho : A) (bounds : ∀ i,O.lt (v i) (O.pow rho)) :
    ∀ n,O.lt (prefixSum O v n) (O.pow rho) := by
  intro n
  induction n with
  | zero=>exact O.powPositive _
  | succ n ih=>exact O.powAddClosed ih (bounds n)
/-- Lower bound by a fixed repeated rank; no assumption of nondecreasing
    schedule, and other increments can be arbitrarily interspersed. -/
theorem repeatedPrefix (beta v : Nat→A)
    (fair : ∀ i start,∃ j,start≤j∧beta j=beta i)
    (lower : ∀ i,O.le (O.pow (beta i)) (v i)) (i k : Nat) :
    ∃ n,O.le (repeatAdd O.zero O.add (O.pow (beta i)) k) (prefixSum O v n) := by
  induction k with
  | zero=>exact ⟨0,O.leRefl _⟩
  | succ k ih=>
    obtain ⟨n,hn⟩:=ih
    obtain ⟨j,lj,eq⟩:=fair i n
    have pre := O.leTrans hn (prefixMono O v lj)
    have inc:=lower j
    rw [eq] at inc
    exact ⟨j+1,O.addMono pre inc⟩
/-- Exact fair ordinal sum identity, permitting a larger increment
    at a child provided it is still strictly below the target power. -/
theorem fairPrefixSup (beta v : Nat→A)
    (fair : ∀ i start,∃ j,start≤j∧beta j=beta i)
    (lower : ∀ i,O.le (O.pow (beta i)) (v i))
    (upper : ∀ i,O.lt (v i) (O.pow (sourceRank O beta))) :
    O.sup (prefixSum O v)=O.pow (sourceRank O beta) := by
  apply O.leAnti
  · exact O.supLeast (fun n=>O.ltLe (prefixUpper O v _ upper n))
  · have oneRank (i : Nat) : O.le (O.pow (O.succ (beta i))) (O.sup (prefixSum O v)) := by
      rw [O.powSuccRepeat]
      apply O.supLeast
      intro k
      obtain ⟨n,h⟩:=repeatedPrefix O beta v fair lower i k
      exact O.leTrans h (O.supUpper _ n)
    unfold sourceRank
    rw [O.powSup]
    exact O.supLeast oneRank
theorem fairStageSup (seed : A) (beta v : Nat→A)
    (fair : ∀ i start,∃ j,start≤j∧beta j=beta i)
    (lower : ∀ i,O.le (O.pow (beta i)) (v i))
    (upper : ∀ i,O.lt (v i) (O.pow (sourceRank O beta))) :
    O.sup (stage O seed v)=O.add seed (O.pow (sourceRank O beta)) := by
  have stageEq : stage O seed v=(fun i=>O.add seed (prefixSum O v i)) :=
    funext (stageAsPrefix O seed v)
  rw [stageEq,←O.addSup,fairPrefixSup O beta v fair lower upper]
/-- Greatest-seed recurrence: each child root adds exactly ω^β. -/
theorem greatestSeedStageSup (seed : A) (beta : Nat→A)
    (fair : ∀ i start,∃ j,start≤j∧beta j=beta i) :
    O.sup (stage O seed (fun i=>O.pow (beta i)))=O.add seed (O.pow (sourceRank O beta)) :=
  fairStageSup O seed beta _ fair (fun _=>O.leRefl _)
    (fun i=>O.powStrict (betaBelow O beta i))
/-- Arbitrary initial class order type: each child increases the
    type by ω^β or ω^β+1 (the terminal child increment is 1).
    Both cases yield the same active supremum. -/
theorem arbitrarySeedStageSup (seed : A) (beta v : Nat→A)
    (fair : ∀ i start,∃ j,start≤j∧beta j=beta i)
    (shape : ∀ i,v i=O.pow (beta i)∨v i=O.add (O.pow (beta i)) (O.pow O.zero)) :
    O.sup (stage O seed v)=O.add seed (O.pow (sourceRank O beta)) := by
  apply fairStageSup O seed beta v fair
  · intro i
    rcases shape i with eq|eq
    · rw [eq];exact O.leRefl _
    · rw [eq]
      have h:=O.addMono (O.leRefl (O.pow (beta i))) (O.zeroMin (O.pow O.zero))
      rw [O.addZero] at h
      exact h
  · intro i
    rcases shape i with eq|eq
    · rw [eq];exact O.powStrict (betaBelow O beta i)
    · rw [eq]
      exact O.powAddClosed (O.powStrict (betaBelow O beta i)) (O.powStrict (sourcePositive O beta))
theorem stageTypeSup (seed : A) (beta : Nat→A) :
    O.sup (fun i=>O.succ (stage O seed (fun j=>O.pow (beta j)) i))=
    O.sup (stage O seed (fun j=>O.pow (beta j))) := by
  let s:=stage O seed (fun j=>O.pow (beta j))
  apply O.leAnti
  · apply O.supLeast
    intro i
    have lt : O.lt (s i) (s (i+1)) := O.addPositive (O.powPositive (beta i))
    exact O.leTrans (O.succLeast lt) (O.supUpper s (i+1))
  · apply O.supLeast
    intro i
    exact O.leTrans (O.ltLe (O.succStrict (s i))) (O.supUpper (fun j=>O.succ (s j)) i)
theorem greatestSeedTypeSup (seed : A) (beta : Nat→A)
    (fair : ∀ i start,∃ j,start≤j∧beta j=beta i) :
    O.sup (fun i=>O.succ (stage O seed (fun j=>O.pow (beta j)) i))=
      O.add seed (O.pow (sourceRank O beta)) := by
  rw [stageTypeSup,greatestSeedStageSup O seed beta fair]
theorem terminalGreatestSeed (seed : A) : O.add seed (O.pow O.zero)=O.succ seed := by
  rw [O.powZero,O.addOne]
#print axioms repeatedPrefix
#print axioms fairPrefixSup
#print axioms greatestSeedStageSup
#print axioms arbitrarySeedStageSup
#print axioms greatestSeedTypeSup
#print axioms terminalGreatestSeed
end NativeOrdinalFairSum
