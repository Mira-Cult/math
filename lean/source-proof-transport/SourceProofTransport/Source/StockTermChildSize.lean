import SourceProofTransport.Source.StockTermRefuteQuote

/-! A real child-header bound for the actual current relation code.
Grow is computed from the original descriptors. Child Trees do not
exist when either exact branch is prepared. -/
namespace StockTermChildSize
open Z3Source RichGentzen RichGentzen.Signed
open StockSealedRelationTermSelf StockTermRefuteQuote

def roster : Sketch → List Request
  | .ready _ => []
  | .hole q => [q]
  | .andF _ _ p q => roster p ++ roster q
  | .notT _ p | .notF _ p | .andT _ _ p | .allT _ _ _ p | .fresh _ _ _ p => roster p

def Bounded (p : Sketch) (n : Nat) : Prop := ∀ r ∈ roster p, descNodes r.d ≤ n

def ContinueBound (k : Continue) (n : Nat) : Prop :=
  ∀ C p, k C = some p → Bounded p n

def growth (m : Nat) : Nat → Nat
  | 0 => m
  | j+1 => 2 + 2 * growth m j

theorem self_le (m j : Nat) : m ≤ growth m j := by
  induction j with
  | zero => exact .refl
  | succ j ih =>
    simp only [growth]
    omega

theorem monoDepth (m : Nat) {i j : Nat} (h : i ≤ j) :
    growth m i ≤ growth m j := by
  induction h with
  | refl => exact .refl
  | step _ ih =>
    simp only [growth]
    omega

theorem monoArg {a b : Nat} (h : a ≤ b) (i : Nat) :
    growth a i ≤ growth b i := by
  induction i with
  | zero => exact h
  | succ i ih =>
    simp only [growth]
    omega

theorem shiftGrowth (m i : Nat) : growth (2+2*m) i = growth m (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [growth,ih]

theorem boundMono {p : Sketch} {m n : Nat} (h : Bounded p m) (le : m ≤ n) :
    Bounded p n := fun r hr => Nat.le_trans (h r hr) le

theorem method (x a y b : E) {k : Continue} {n : Nat} (h : ContinueBound k n) :
    ContinueBound (fun C => useMethod x a y b C k) n := by
  intro C p got
  unfold useMethod at got
  simp only [bind,Option.bind] at got
  split at got
  · contradiction
  · rename_i q step
    cases Option.some.inj got
    simpa only [Bounded,impT',roster,List.nil_append] using h _ q step

theorem iffStep (z : E) (t : SortTy) (x a y b : E) (q : Desc) (m : Mode) (rev : Bool)
    {k : Continue} {n : Nat} (cnt : descNodes q ≤ n) (h : ContinueBound k n) :
    ContinueBound (fun C => openIff z t x a y b q m rev C k) n := by
  intro C p got
  cases cv : rev
  all_goals
    simp only [openIff,cv,Bool.false_eq_true,ite_true,ite_false,bind,Option.bind] at got
    split at got
    · contradiction
    · rename_i j step
      have rest : Bounded j n := by
        first | exact method x a y b h _ _ step | exact method y b x a h _ _ step
      cases Option.some.inj got
      intro r here
      simp only [impT',roster,List.singleton_append,List.mem_cons] at here
      cases here with
      | inl replaced =>
        subst r
        simpa only [raiseNodes] using cnt
      | inr arrived => exact rest _ arrived

theorem openStep (t : SortTy) (x y a b : E) (q : Desc) (rev : Bool)
    {k : Continue} {n : Nat} (cnt : descNodes q ≤ n) (h : ContinueBound k n) :
    ContinueBound (fun C => opening t x y a b q rev C k) n := by
  intro C p got
  unfold opening at got
  simp only [bind,Option.bind] at got
  split at got
  · contradiction
  · rename_i j step
    cases Option.some.inj got
    change Bounded j n
    exact iffStep _ t x a y b (q.raise 2) .relation rev (by simpa only [raiseNodes] using cnt) h _ j step

theorem pointStep (t : SortTy) (x y b : E) (q : Desc) (rev : Bool)
    {k : Continue} {n : Nat} (cnt : descNodes q ≤ n) (h : ContinueBound k n) :
    ContinueBound (fun C => point t x y b q rev C k) n := by
  intro C p got
  unfold point at got
  simp only [bind,Option.bind] at got
  split at got
  · contradiction
  · rename_i j step
    cases Option.some.inj got
    change Bounded j n
    exact iffStep _ t x b y b (q.raise 1) .good rev (by simpa only [raiseNodes] using cnt) h _ j step

theorem moveStep (t : SortTy) (d : Desc) :
    ∀ (off : Nat) (a b : E) (q : Desc) (rev : Bool) (C : Br) (k : Continue) (p : Sketch)
      (m n : Nat), descNodes q ≤ m → growth m (descNodes d) ≤ n → ContinueBound k n →
      move t d off a b q rev C k = some p → Bounded p n := by
  induction d with
  | natSelf | natTermSelf | natLink =>
    intro off a b q rev C k p m n cnt budget h got
    cases got
  | read x y port =>
    intro off a b q rev C k p m n cnt budget h got
    simp only [move] at got
    split at got
    · exact openStep t x y a b q rev (Nat.le_trans cnt (Nat.le_trans (self_le m _) budget)) h _ _ got
    · contradiction
  | diagonal x y ig ip =>
    intro off a b q rev C k p m n cnt budget h got
    simp only [move] at got
    split at got
    · have more : descNodes (.trans (.sym q) q) ≤ growth m (descNodes (.diagonal x y ig ip)) := by
        rw [thereNodes]
        simp only [descNodes,growth]
        omega
      have more' := Nat.le_trans more budget
      have qAlso := Nat.le_trans cnt (Nat.le_trans (self_le m _) budget)
      split at got
      · refine pointStep t x y b _ true more' ?_ _ _ got
        intro D v local'
        exact openStep t x x a b _ true (by simpa only [raiseNodes] using qAlso) h _ _ local'
      · refine openStep t x x a b _ false qAlso ?_ _ _ got
        intro D v local'
        exact pointStep t x y b _ false (by simpa only [raiseNodes] using more') h _ _ local'
    · contradiction
  | sym d ih =>
    intro off a b q rev C k p m n cnt budget h got
    have next : descNodes (.sym q) ≤ 2+2*m := by simp only [descNodes]; omega
    have wide : growth (2+2*m) (descNodes d) = growth m (descNodes (.sym d)) := by
      rw [shiftGrowth]
      congr 1
      simp only [descNodes]; omega
    rw [← wide] at budget
    exact ih _ _ _ _ _ _ _ _ _ _ next budget h got
  | trans h j il ir =>
    intro off a b q rev C k p m n cnt budget endK got
    let more := 2+2*m
    let big := growth m (descNodes (.trans h j))
    have wideL : growth more (descNodes h) ≤ big := by
      unfold more big
      rw [shiftGrowth]
      apply monoDepth
      simp only [descNodes]; omega
    have wideR : growth more (descNodes j) ≤ big := by
      unfold more big
      rw [shiftGrowth]
      apply monoDepth
      simp only [descNodes]; omega
    have old : descNodes q ≤ more := by unfold more; omega
    have add : descNodes (.trans (.sym q) q) ≤ more := by rw [thereNodes]; unfold more; omega
    simp only [move] at got
    split at got
    · refine ir _ _ _ _ _ _ _ _ more n add (Nat.le_trans wideR budget) ?_ got
      intro D v local'
      exact il _ _ _ _ _ _ _ _ more n (by simpa only [raiseNodes] using old)
        (Nat.le_trans wideL budget) endK local'
    · refine il _ _ _ _ _ _ _ _ more n old (Nat.le_trans wideL budget) ?_ got
      intro D v local'
      exact ir _ _ _ _ _ _ _ _ more n (by simpa only [raiseNodes] using add)
        (Nat.le_trans wideR budget) endK local'

theorem refute (t : SortTy) (r : Request) (x y : E) {p : Sketch}
    (got : setRefute t r x y = some p) : Bounded p (growth 1 (descNodes r.d)) := by
  unfold setRefute at got
  simp only [bind,Option.bind] at got
  split at got
  · contradiction
  · rename_i l left
    simp only [] at got
    split at got
    · contradiction
    · rename_i z right
      have empty (a b : E) : ContinueBound (fun _ => some (.ready (.clash a b))) (growth 1 (descNodes r.d)) := by
        intro C q now
        cases Option.some.inj now
        intro k h; cases h
      have L : Bounded l (growth 1 (descNodes r.d)) :=
        by refine moveStep t r.d _ _ _ _ _ _ _ _ 1 _ ?_ (Nat.le_refl _) (empty _ _) left
           exact Nat.le_refl 1
      have R : Bounded z (growth 1 (descNodes r.d)) :=
        by refine moveStep t r.d _ _ _ _ _ _ _ _ 1 _ ?_ (Nat.le_refl _) (empty _ _) right
           exact Nat.le_refl 1
      cases Option.some.inj got
      intro k h
      simp only [impF',roster,List.mem_append] at h
      exact h.elim (L _) (R _)

theorem exactChild {k rank : Nat} {C : Br} {p : Sketch} {rs}
    (h : StockBucketOrderedFill.Shape k rank C p rs) : roster p = rs := by
  induction h <;> simp_all only [roster]

theorem prepared {k rank : Nat} {r : Request} {p : Sketch} {rs}
    (higher : 0 < r.sort.level) (h : prepare k r = some p)
    (shape : StockBucketOrderedFill.Shape k rank r.roof p rs) :
    ∀ q ∈ rs, descNodes q.d ≤ growth 1 (descNodes r.d) := by
  have noChoice : Bounded p (growth 1 (descNodes r.d)) := by
    cases r with
    | mk sort mode d roof port =>
      cases sort with
      | nat => exact False.elim (Nat.not_lt_zero _ higher)
      | set t =>
        simp only [prepare,bind,Option.bind] at h
        split at h
        · contradiction
        · dsimp only at h
          split at h
          · contradiction
          · dsimp only at h
            split at h
            · contradiction
            · exact refute t _ _ _ h
  rw [← exactChild shape]
  exact noChoice

#print axioms moveStep
#print axioms refute
#print axioms exactChild
#print axioms prepared

end StockTermChildSize
