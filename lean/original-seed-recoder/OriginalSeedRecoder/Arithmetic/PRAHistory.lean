import OriginalSeedRecoder.Arithmetic.PRALoop
namespace Aperture.PRA
open Bridge Code

/-! Backward storage, forward reading: every use of induction has a fixed
    end n as a parameter. No induction over lists or reachable states. -/
namespace History
variable {M : Type} [Ops M] [Model M] {h : PR 2} {x : M}

def event (h : PR 2) (x i : M) := head (at2 h (S i) x)
def part (h : PR 2) (x n j : M) := G (roll j (at2 h n x))
def suff (h : PR 2) (x n i : M) := part h x n (n ⊖ₚ i)
def word (h : PR 2) (x n : M) := part h x n n

structure Trace (h : PR 2) (x : M) : Prop where
  start : at2 h Z x = Z
  snoc (i : M) : at2 h (S i) x = consN (event h x i) (at2 h i x)

theorem partZ (h : PR 2) (x n : M) : part h x n Z = Z := by
  rw [part,roll,runZ,sndPair]

theorem suffZ (h : PR 2) (x n : M) : suff h x n Z = word h x n := by
  rw [suff,subZ]; rfl

theorem suffN (h : PR 2) (x n : M) : suff h x n n = Z := by
  rw [suff, subSelf, partZ]

theorem addInv {i n : M} (t : i ≤ₚ n) : n ⊖ₚ (n ⊖ₚ i) = i := by
  have u := cancelRight i (n ⊖ₚ i)
  rw [invSub _ _ t] at u; exact u

/-- After j reversals the unconsumed stack is exactly the earlier stack at n-j.
    Its newly built suffix has numeric code at least j. -/
theorem rolling (tr : Trace h x) (n j : M) (b : j ≤ₚ n) :
    roll j (at2 h n x) = pairN (at2 h (n ⊖ₚ j) x) (part h x n j) ∧ j ≤ₚ part h x n j := by
  refine Model.induction
    (fun i => i ≤ₚ n → roll i (at2 h n x) =
      pairN (at2 h (n ⊖ₚ i) x) (part h x n i) ∧ i ≤ₚ part h x n i)
    (by pra_matrix) ?_ ?_ j b
  · intro _; rw [partZ,subZ,roll,runZ]; exact ⟨rfl, leZ _⟩
  · intro i ih hit
    obtain ⟨m,t⟩ := ih (leTrans (leStep _) hit)
    have e : roll (S i) (at2 h n x) =
        pairN (at2 h (n ⊖ₚ S i) x) (consN (event h x (n ⊖ₚ S i)) (part h x n i)) := by
      rw [ltDiff hit,tr.snoc] at m
      unfold roll at m ⊢
      rw [runS,m,reverseOne]
    have u : part h x n (S i) = consN (event h x (n ⊖ₚ S i)) (part h x n i) := by
      rw [part,e,sndPair]
    rw [u]
    exact ⟨e,leTrans (leSucc t) (consGrows _ _)⟩

theorem enough (tr : Trace h x) (n : M) : n ≤ₚ word h x n :=
  (rolling tr n n (leR _)).2

theorem suffStep (tr : Trace h x) {i n : M} (hit : i <ₚ n) :
    suff h x n i = consN (event h x i) (suff h x n (S i)) := by
  let j := n ⊖ₚ S i
  have t : j ≤ₚ n := by
    have b := leParts' (S i) j
    rw [show S i ⊕ₚ j = n from invSub _ _ hit] at b; exact b
  have m := (rolling tr n j t).1
  rw [show n ⊖ₚ j = S i from addInv hit, tr.snoc] at m
  unfold suff
  rw [ltDiff hit]
  change G (roll (S j) (at2 h n x)) = consN _ (part h x n j)
  unfold roll at m ⊢
  rw [runS,m,reverseOne,sndPair]

theorem skipTrace (tr : Trace h x) (n : M) :
    run skip n (pairN (word h x (S n)) (word h x n)) =
      pairN (consN (event h x n) Z) Z := by
  have scans : ∀ i, i ≤ₚ n →
      run skip i (pairN (word h x (S n)) (word h x n)) =
        pairN (suff h x (S n) i) (suff h x n i) := by
    refine Model.induction (fun i => i ≤ₚ n →
      run skip i (pairN (word h x (S n)) (word h x n)) =
        pairN (suff h x (S n) i) (suff h x n i)) (by pra_matrix) ?_ ?_
    · intro _
      rw [suffZ,suffZ,runZ]
    · intro i ih hit
      rw [runS,ih (leTrans (leStep _) hit),suffStep tr (leTrans hit (leStep _)),
        suffStep tr hit,skipEq]
  rw [scans n (leR _),suffN,suffStep tr (leR _),suffN]

theorem validTrace (tr : Trace h x) {f s : PR 2}
    (live : ∀ i, at2 f (at2 s i x) (event h x i) = S (at2 s (S i) x)) (n : M) :
    run (advance f) n (pairN (word h x n) (S (at2 s Z x))) = pairN Z (S (at2 s n x)) := by
  have scans : ∀ i, i ≤ₚ n →
      run (advance f) i (pairN (word h x n) (S (at2 s Z x))) =
        pairN (suff h x n i) (S (at2 s i x)) := by
    refine Model.induction (fun i => i ≤ₚ n →
      run (advance f) i (pairN (word h x n) (S (at2 s Z x))) =
        pairN (suff h x n i) (S (at2 s i x))) (by pra_matrix) ?_ ?_
    · intro _
      rw [runZ,suffZ]
    · intro i ih hit
      rw [runS,ih (leTrans (leStep _) hit),suffStep tr hit,advanceLive,live]
  rw [scans n (leR _),suffN]

theorem accepted (tr : Trace h x) {f s : PR 2}
    (ok : ∀ i, at2 f (at2 s i x) (event h x i) = S (at2 s (S i) x)) (n : M) :
    at1 liveTest (run (advance f) (word h x n) (pairN (word h x n) (S (at2 s Z x)))) = O := by
  rw [pad (validTrace tr ok n) (advanceStop _ _) (enough tr n),live]

theorem runFirst (u : PR 1) (n s : M) : run u (S n) s = run u n (at1 u s) := by
  have p := runPlus u (S Z) n s
  rw [addSucc,addZero,runS u Z,runZ] at p; exact p

theorem earlier (tr : Trace h x) (g d n : M) :
    at2 compareWords (consN g (consN d (word h x (S n)))) (consN g (consN d (word h x n))) = O := by
  apply skipSuccess (a:=event h x n) (u:=Z) (i:=S (S n))
  · rw [runFirst,skipEq,runFirst,skipEq,skipTrace tr]
  · have b := leTrans (leSucc (enough tr (S n))) (consGrows d _)
    exact leTrans b (leTrans (leStep _) (consGrows g _))

#print axioms accepted
#print axioms earlier
end History
end Aperture.PRA
