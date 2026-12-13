import Z2LexicalBM4Shadow
namespace NearParent
open Z2LexicalBM4Shadow

def lastCol (h p w : Nat) : List Nat :=
  List.replicate p 2 ++ (List.replicate w 1 ++ List.replicate (h-(p+w)) 0)

def matrix (h p w : Nat) : Matrix :=
  [List.replicate h 0, List.replicate h 1, lastCol h p w]

theorem lastAt (h p w r : Nat) (hr : r < h) :
    (lastCol h p w)[r]? = some (if r < p then 2 else if r < p+w then 1 else 0) := by
  by_cases a : r < p
  · rw [lastCol, List.getElem?_append_left (by simpa using a)]
    simp [a]
  · rw [lastCol, List.getElem?_append_right (by simp; omega)]
    by_cases b : r < p+w
    · rw [List.getElem?_append_left (by simp; omega)]
      simp [a,b, show r-p < w by omega]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp [a,b, show r-p-w < h-(p+w) by omega]

theorem p0 (h p w r : Nat) : parent (matrix h p w) r 0 = none := by
  cases r <;> rfl

theorem p1 (h p w r : Nat) (hr : r<h) : parent (matrix h p w) r 1 = some 0 := by
  induction r with
  | zero => simp [parent, matrix, greatestBelow, entryLt, entry,  hr]
  | succ r ih =>
    have hprev : r < h := by omega
    have q := ih hprev
    change parent [List.replicate h 0, List.replicate h 1, lastCol h p w] r 1 = some 0 at q
    simp [parent,matrix,greatestBelow,entryLt,entry,hr,ancestors,q]

theorem entry_0 (h p w r : Nat) (hr : r<h) : entry (matrix h p w) 0 r = some 0 := by
  simp [matrix,entry,hr]
theorem entry_1 (h p w r : Nat) (hr : r<h) : entry (matrix h p w) 1 r = some 1 := by
  simp [matrix,entry,hr]
theorem entry_2 (h p w r : Nat) (hr : r<h) :
    entry (matrix h p w) 2 r = some (if r < p then 2 else if r < p+w then 1 else 0) := by
  simpa [matrix,entry] using lastAt h p w r hr

theorem p2 (h p w r : Nat) (hr : r < h) :
    parent (matrix h p w) r 2 = if r < p then some 1 else if r < p+w then some 0 else none := by
  induction r with
  | zero =>
    simp only [parent, matrix, List.length_cons, List.length_nil, greatestBelow,
      Nat.reduceAdd, Nat.reduceLT, if_true]
    change (if entryLt (matrix h p w) 0 1 2 then some 1
      else if entryLt (matrix h p w) 0 0 2 then some 0 else none) = _
    simp only [entryLt,entry_0 h p w 0 hr,entry_1 h p w 0 hr,entry_2 h p w 0 hr]
    by_cases a : 0 < p <;> by_cases b : 0 < p+w <;> simp [a,b]
  | succ r ih =>
    have hprev : r < h := by omega
    have a0 := p0 h p w r
    have a1 := p1 h p w r hprev
    have b0 := entry_0 h p w r.succ hr
    have b1 := entry_1 h p w r.succ hr
    have b2 := entry_2 h p w r.succ hr
    have t := ih hprev
    have shape : 2 < (matrix h p w).length := by simp [matrix]
    rw [parent, if_pos shape]
    change (if (ancestors (parent (matrix h p w) r) 2 2).contains 1 &&
        entryLt (matrix h p w) r.succ 1 2 then some 1
        else if (ancestors (parent (matrix h p w) r) 2 2).contains 0 &&
        entryLt (matrix h p w) r.succ 0 2 then some 0 else none) = _
    by_cases a : r < p <;> by_cases b : r < p+w <;>
    by_cases c : r.succ < p <;> by_cases d : r.succ < p+w <;>
    simp [entryLt,b0,b1,b2,ancestors,a0,a1,t,a,b,c,d] <;> omega

theorem lastLength (h p w : Nat) (hpw : p+w ≤ h) :
    (lastCol h p w).length = h := by
  simp [lastCol]
  omega

private theorem greatestThreshold (P : Nat → Bool) (n cut : Nat)
    (hcut : cut ≤ n) (key : ∀ i, i < n → P i = decide (i < cut)) :
    greatestBelow P n = if cut = 0 then none else some (cut-1) := by
  induction n with
  | zero =>
    have h : cut = 0 := by omega
    simp [greatestBelow,h]
  | succ n ih =>
    by_cases h : cut = n+1
    · have hk := key n (by omega)
      simp [greatestBelow,h,hk]
    · have hb : cut ≤ n := by omega
      have hn : ¬ n < cut := by omega
      have hk := key n (by omega)
      have hsub : ∀ i, i < n → P i = decide (i < cut) := fun i hi => key i (by omega)
      simp [greatestBelow,hk,hn,ih hb hsub]

theorem topAt2 (h p w : Nat) (hpw : p+w ≤ h) (positive : 0 < p+w) :
    topAt (matrix h p w) 2 = some ⟨p+w-1, if w=0 then 1 else 0⟩ := by
  let has := fun i => (parent (matrix h p w) i 2).isSome
  have key : ∀ i, i < h → has i = decide (i < p+w) := by
    intro i hi
    unfold has
    rw [p2 h p w i hi]
    by_cases a : i < p <;> by_cases b : i < p+w <;> simp [a,b] <;> omega
  have search := greatestThreshold has h (p+w) hpw key
  have nz : p+w ≠ 0 := by omega
  simp only [if_neg nz] at search
  change (do
    let r ← greatestBelow has (lastCol h p w).length
    let b ← parent (matrix h p w) r 2
    pure (⟨r,b⟩ : Pivot)) = _
  rw [lastLength h p w hpw,search]
  change (parent (matrix h p w) (p+w-1) 2).bind (fun b => some (⟨p+w-1,b⟩ : Pivot)) = _
  have hr : p+w-1 < h := by omega
  have rlt : p+w-1 < p+w := by omega
  have pin := p2 h p w (p+w-1) hr
  by_cases noW : w = 0
  · have lt : p+w-1 < p := by omega
    rw [pin,if_pos lt]
    simp [noW]
  · have lt : ¬ p+w-1 < p := by omega
    simp [pin,lt,noW,rlt]

private def updateHeight (a : Nat) : Nat × Nat → Nat :=
  fun (x,k) => if x == 0 then a else k+1

private theorem foldHeightBound (xs : List Nat) (b a : Nat) (ha : a ≤ b) :
    ((xs.zipIdx b).foldl updateHeight a) ≤ b + xs.length := by
  induction xs generalizing b a with
  | nil => simpa using ha
  | cons x xs ih =>
    simp only [List.zipIdx_cons,List.foldl_cons,List.length_cons]
    have hb : updateHeight a (x,b) ≤ b+1 := by
      unfold updateHeight
      simp
      split <;> omega
    have := ih (b+1) (updateHeight a (x,b)) hb
    omega

theorem support_le_length (xs : List Nat) : supportHeight xs ≤ xs.length := by
  change (xs.zipIdx.foldl updateHeight 0) ≤ xs.length
  simpa using foldHeightBound xs 0 0 (by omega)

private theorem foldHeightOnes (n b a : Nat) :
    (((List.replicate n (1:Nat)).zipIdx b).foldl updateHeight a) =
      if n=0 then a else b+n := by
  induction n generalizing b a with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.zipIdx_cons,List.foldl_cons]
    have x := ih (b+1) (b+1)
    change ((List.zipIdx (List.replicate n 1) (b+1)).foldl updateHeight (b+1)) = _
    rw [x]
    by_cases h : n=0 <;> simp [h] <;> omega

theorem support_ones (h : Nat) : supportHeight (List.replicate h 1) = h := by
  change ((List.replicate h 1).zipIdx.foldl updateHeight 0) = h
  rw [foldHeightOnes]
  split <;> omega

private theorem maxFoldBound (a : Matrix) (n h : Nat) (hn : n≤h)
    (bound : ∀ x ∈ a, supportHeight x≤h) :
    a.foldl (fun k x => max k (supportHeight x)) n ≤ h := by
  induction a generalizing n with
  | nil => exact hn
  | cons b a ih =>
    change a.foldl _ (max n (supportHeight b)) ≤ h
    apply ih _ (Nat.max_le.mpr ⟨hn, bound b (by simp)⟩)
    intro c hc
    exact bound c (by simp [hc])

private theorem maxFoldGe (a : Matrix) (n : Nat) :
    n ≤ a.foldl (fun k x => max k (supportHeight x)) n := by
  induction a generalizing n with
  | nil => exact Nat.le_refl _
  | cons b a ih =>
    change n ≤ a.foldl _ (max n (supportHeight b))
    exact Nat.le_trans (Nat.le_max_left ..) (ih _)

private theorem maxFoldWitness (a : Matrix) (n : Nat) {x : List Nat} (mem : x ∈ a) :
    supportHeight x ≤ a.foldl (fun k x => max k (supportHeight x)) n := by
  induction a generalizing n with
  | nil => simp at mem
  | cons b a ih =>
    change supportHeight x ≤ a.foldl _ (max n (supportHeight b))
    rcases List.mem_cons.mp mem with eq | rest
    · subst x
      exact Nat.le_trans (Nat.le_max_right ..) (maxFoldGe _ _)
    · exact ih _ rest

/-- One preserved all-ones column fixes the normalized height, irrespective
    of all other bounded nonnegative columns. -/
theorem trim_of_ones (a : Matrix) (h : Nat) (bound : ∀ x∈a, x.length≤h)
    (ones : List.replicate h 1 ∈ a) : trim a = a := by
  have le := maxFoldBound a 0 h (by omega)
    (fun x mem => Nat.le_trans (support_le_length x) (bound x mem))
  have ge := maxFoldWitness a 0 ones
  rw [support_ones] at ge
  unfold trim
  rw [Nat.le_antisymm le ge]
  change a.map (fun x => x.take h) = a
  calc
    _ = a.map id := List.map_congr_left (fun x hx => List.take_of_length_le (bound x hx))
    _ = a := List.map_id a

theorem valid (h p w : Nat) (bounds : p+w ≤ h) :
    validMatrix (matrix h p w) = true := by
  have len := lastLength h p w bounds
  have B : ∀ x ∈ matrix h p w, x.length ≤ h := by
    intro x hx
    simp [matrix] at hx
    rcases hx with h0 | h1 | h2
    · rw [h0]; simp
    · rw [h1]; simp
    · rw [h2,len]
      exact Nat.le_refl _
  have M : List.replicate h 1 ∈ matrix h p w := by simp [matrix]
  have tr := trim_of_ones (matrix h p w) h B M
  simp only [validMatrix,tr,decide_true,Bool.and_true]
  simp [matrix,rectangular,len]

#print axioms p2
#print axioms trim_of_ones
#print axioms topAt2
end NearParent
